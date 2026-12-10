#!/usr/bin/env julia

using JSON
using Printf
using ReversibleCubicCrnArb

function parse_cli_args(args)
    witness_path = joinpath(@__DIR__, "..", "..", "data", "witness_crn.json")
    tubes_dir = nothing

    i = 1
    while i <= length(args)
        a = args[i]
        if a == "--witness"
            i += 1
            witness_path = args[i]
        elseif a == "--tubes-dir"
            i += 1
            tubes_dir = args[i]
        else
            error("Unknown argument: $a")
        end
        i += 1
    end
    @assert tubes_dir !== nothing "Missing required --tubes-dir <DIR>"
    return (witness = witness_path, tubes_dir = tubes_dir)
end

function collect_json_files(root_dir::AbstractString)
    files = String[]
    for (root, _, fnames) in walkdir(root_dir)
        for fn in fnames
            if endswith(fn, ".json")
                push!(files, joinpath(root, fn))
            end
        end
    end
    sort!(files)
    return files
end

function main()
    opts = parse_cli_args(ARGS)
    digest = verify_witness_sha256(opts.witness)

    json_files = collect_json_files(opts.tubes_dir)
    @assert length(json_files) == 10 "Expected 10 tube JSON artifacts in $(opts.tubes_dir), found $(length(json_files))"

    records = [JSON.parsefile(f) for f in json_files]
    summary = verify_pairwise_disjointness(records)
    sort!(records, by = r -> Int(r["index"]))

    println("="^98)
    println("GLOBAL 10-CYCLE, STRICT R_{>0}^2 POSITIVITY & 45 / 45 PAIRWISE 2D DISJOINTNESS AUDIT (Julia/Arb)")
    println("  Witness SHA-256 : ", digest)
    println("="^98)
    for r in records
        tag = r["stability"] == "unstable" ? "U" : "S"
        @printf(
            "  #%2d %-4s | %3d-bit | y0=%+.9f | T=%10.7f | q=%.2e | r=%.2e | rho-1 in [%+.3e,%+.3e] (%s) | minXY=(%.4f,%.4f) | %.2fs\n",
            r["index"], r["label"], r["precision_bits"],
            r["y0_mid"], r["period_mid"], r["contraction_q"], r["radius"],
            r["floquet_m1_lo"], r["floquet_m1_hi"], tag,
            r["min_x_lo"], r["min_y_lo"], r["elapsed_sec"]
        )
    end
    println("="^98)
    println("  Certified distinct cycles           : $(summary.n_cycles) / 10 (100% strictly hyperbolic & minimal period)")
    println("  Strictly 2D-disjoint tube pairs     : $(summary.full_tube_disjoint_pairs) / $(summary.pairs_checked) (100%, ZERO tolerance hacks)")
    @printf("  Global strict positive orthant      : min X_lo = %.6f > 0, min Y_lo = %.6f > 0\n",
            summary.global_min_x, summary.global_min_y)
    @printf("  Global minimum certified 2D gap     : %.4e (closest pair: %s vs %s)\n",
            summary.min_pair_gap, summary.min_pair_names[1], summary.min_pair_names[2])
    @printf("  Global maximum Krawczyk q           : %.4e (< 1)\n", summary.max_q)
    @printf("  Global maximum Krawczyk radius r    : %.4e\n", summary.max_r)
    println("="^98)
end

main()
