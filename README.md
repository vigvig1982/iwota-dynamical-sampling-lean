# What Time Reveals
## Open Problems in Dynamical Sampling Posed by Akram Aldroubi

Vignon Oussa · Lean 4 supplement 9 · 25 December 2026

This archive accompanies the revised Appendix A of the IWOTA 2026 manuscript. It contains the Lean project, its verification records and the code and data for the numerical illustrations. The companion PDF, `IWOTA-Lean-Certification-v9.pdf`, gives the mathematical statements and the scope of the checks by section. It is distributed separately.

## Research prompt guide

*From a Question to a Checked Proof* follows the paper from the observation-window problem through proof writing and Lean verification. It pairs seven original requests from the author's conversation with 22 reusable prompts reconstructed from the discussion, manuscript, progress tables and Lean files.

* [Printable PDF](prompt-guide/What-Time-Reveals-Prompt-Guide.pdf) — Start on page 3 with a two-reading thermometer exercise. Pages 5–6 explore the uniform lower bound in Theorem 2.1.
* [Interactive HTML](prompt-guide/What-Time-Reveals-Prompt-Guide.html) — Select **Download raw file** on GitHub, then open the saved file in a browser to copy prompts and their mathematical setup. It works offline.
* [Editable Markdown](prompt-guide/What-Time-Reveals-Prompt-Guide.md) — Read the prompts on GitHub or adapt the starter prompt and progress table for your own project.

## What the checks establish

The Lean kernel replayed 870 theorems and 28 lemmas in 69 modules. These include intermediate results and checks on recorded data. Dependencies in the individual reports are confined to `propext`, `Classical.choice` and `Quot.sound`. Lean verifies a formal proof against its declared hypotheses. The correspondence with the article is a mathematical assessment.

| Material in the paper | Coverage |
|---|---:|
| Numbered theorems, lemmas, propositions and corollaries | 37 of 37 |
| Numbered examples | 5 of 5 |
| Numbered remarks | 5 of 5 |
| Supplementary arguments and figures reviewed | 18 of 18 |
| Numerical illustrations | 23 checks on recorded outputs |

## Finding a proof

* [The declaration index](Theorem-index.md) links all 898 theorems and lemmas to source files and lines. The common namespace is `Sampling`.
* [The supplementary review](Supplement.md) gives statements, qualifications and links for the items reviewed in revision 9.
* [The full inventory](Results.json) gives each manuscript reference, page, topic, status, claim, scope and associated Lean names, in that order. The numbered list contains the 47 results, examples and remarks. The other list contains 18 further mathematical entries and one entry for numerical illustrations.
* [The verification transcript](verification.txt) reports the kernel replay and dependencies. [The audit file](audit.json) records SHA-256 hashes and source locations.

## Numerical evidence

The supplied examples.py ran successfully under NumPy 2.3.5. Its 23 checks are separate from the Lean proof totals. The Lean results include 23 exact comparisons of fixed numerical outputs in Snapshots.lean and seven proofs about recorded data in Recorded.lean. The data files preserve exact integer ratios. Python computes or reduces the observations, including maxima, numerical ranks, distances and fitted parameters. Lean checks the displayed inequalities for those inputs.

The amplitude fit uses the combined tolerance 10⁻⁷ + 10⁻⁵ times the magnitude of the reference amplitude. The comparison in Example 8.8 uses all 18 real and imaginary components of two complex 3 × 3 matrices. The eight reduced moments are checked in pairs of real and imaginary components. These checks establish inequalities on this recorded run. They provide no general error theorem for integration, SVD, eigenvalue algorithms, root finding or floating-point arithmetic.

The following commands read the supplied records and regenerate the two sets of numerical proof statements in memory. The second command needs NumPy. The third reruns the original numerical illustrations. Output can vary with the numerical libraries.

```sh
python audit.py --recorded
python numerical/verify_inputs.py
python numerical/examples.py
```

The recording hooks in numerical/capture.py and numerical/snapshots.py document each quantity. Run them only in a separate copy of the numerical directory when collecting fresh data. Running them there writes new data files. The included numerical/rerun.txt is the transcript of the recorded experiment.

## Rebuilding with Lean

The toolchain is Lean 4.28.0. The Lake manifest pins Mathlib at `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Use the package directory as the working directory. The archive excludes compiled objects and the dependency cache.

```sh
lake exe cache get
lake build
lake env lean --run checks/Replay.lean
lake env lean --run checks/Dependencies.lean
lake env lean checks/AllResults.lean
python audit.py
```

The kernel replay loads the external dependencies and checks the compiled project declarations against that base environment. The dependency audit compares the permitted groups. AllResults.lean requests each individual dependency list. The archived combined transcript is in [verification.txt](verification.txt). The recorded-file audit checks hashes, locations, names and individual dependency lists without invoking Lean. SHA256SUMS.txt lists the package contents.
