# Verification record — 11 October 2026

WMI SLURM job **284692** completed with exit status **0:0**. The checked
development uses Lean **4.35.0-rc3**, genuine bubblewrap **0.12.0**, and the
toolchain's bundled Comparator, NanoDa and con-ron. All formal execution took
place on a WMI compute node, with a limit of 2 CPUs, 8 GiB and 20 minutes.
SLURM records 28 seconds and a step peak RSS of 555,160 KiB. These are
verification-run measurements, not total research costs.

The checks were:

1. Verify the frozen input hashes, tool versions and sandbox execution.
2. Run the default `lake build`, including WorkbookAudit, and execute the
   workbook explicitly. Its allowlist checks **302 project declarations**.
3. Inspect the independent Challenge's imports: implicit `Init` and `Std` only.
4. Run Comparator on the eleven selected theorems. All concrete statement
   definitions match, and **Lean, NanoDa and con-ron accept the proofs**.
   The con-ron transcript reports 646 accepted declarations in the exported
   dependency closure, including foundations; this is not a proof-size metric.
5. Execute the repository's `scripts/verify_comparator.py` reproduction helper,
   which again passes all three kernels.
6. Compile a separate negative fixture containing a public Bruck axiom.
   The audit rejects it with `Project axiom declaration`. That fixture is
   outside the submitted proof project and is never imported by Solution.
7. Rehash every tested project input after execution.

The input manifest's SHA-256 is
`a2e1f33b625b1a14e8b61e469871dc3ed95b02a61a6cf181b4632d75b6ec3555`.
It binds all 30 tested project payload files and the separate job infrastructure.
The `project/` entries can be checked directly against this repository's root.
This verification directory was added afterward to carry the receipts; it
does not change any of those 30 tested files.

| File | Evidence |
|---|---|
| `completion.json` | Job outcome, tool binary hashes, selected theorems and kernel commands. |
| `commands.jsonl` | Executed commands, exit codes and timings. The negative test has expected nonzero status. |
| `slurm-accounting.txt` | Independent scheduler completion and resource accounting. |
| `logs/` | Complete stdout and stderr for each recorded check. |
| `input-manifest.json` | Exact frozen input names, byte counts and hashes. |
| `source-preflight.json` | Official metadata, source, configuration and license validators, plus explicit layout checks, for the 30-file source payload. |
| `policy-pins.json` | Exact Palomar policy, verifier and template revisions inspected. |
| `port-source-map.json`, `port.diff` | Complete correspondence with the audited Lean 4.28.0 baseline. |
| `wmi-runner.py`, `wmi-job.sbatch` | Exact verification driver and job specification; retained as evidence, not as an additional project build dependency. |

`wmi-runner.py` expects the original frozen job layout; use the commands in the
root README to verify a normal checkout. Its bubblewrap/libcap source URLs
and hashes are recorded in `completion.json`. No compiled build artifact or
external tool source archive is part of this proof repository.

The only permitted axioms are `propext` and `Quot.sound`. Deliberate Challenge
holes are the statement specification, not accepted Solution proofs. No
Solution dependency contains `sorryAx` or a native-evaluation trust axiom.

These receipts are pre-submission evidence. They are **not** Palomar's hosted
mechanical report, editorial acceptance, registration or human peer review.
