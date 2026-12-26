# From a question to a checked proof

*A prompt guide for mathematical research, writing and Lean 4*

Based on Vignon Oussa’s *What Time Reveals — Open Problems in Dynamical Sampling Posed by Akram Aldroubi* (IWOTA 2026). [Public Lean files](https://github.com/vigvig1982/iwota-dynamical-sampling-lean)  ·  [Version 9 ZIP](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/archive/67ab44f675c14923b7f127dfdaace13119a575ec.zip)

The seven quotations come from the available conversation. The full wording of the early research sessions was unavailable. The 22 working prompts were reconstructed for teaching from the discussion, manuscript, progress tables and Lean files.

## Using this collection

Copy the text under a prompt heading and replace the descriptive fields in brackets. Mathematical intervals such as [0,T] stay as written. Several prompts include the definitions, proof sketch or project address that you would otherwise need from the preceding discussion. The seven original requests appear at the end.

- **Bring your own question.** Begin with 01. For this paper’s original problem, try the filled-in version below it.
- **Try a short exercise.** Run 02 and compare your result with the check below it.
- **Explore the main proof.** Try 05 and 07 before reading the proof sketch in 08.
- **Draft a paper.** Use 03–04 and 09–10. Collect the exact claims before drafting the abstract.
- **Check an existing paper.** Use 11–18 with the manuscript and source files. Use 19–22 for the appendix and a release plan.

## 01–02  ·  Start here

Paste the first prompt into a new conversation with a source you may share. Replace the bracketed fields. If you have no project at hand, the second prompt is a complete exercise.

### 01 · Set the research task

> Work with me on [question] for [audience]. I can share [source, version and pages]. I want [a proof, a counterexample, a paper section or a Lean formalization].
>
> Restate the claim with every quantifier and hypothesis. Separate the source’s wording from your interpretation. Tell me what the unknown is, what is observed and what must be recovered. Identify the smallest example that could disprove the claim.
>
> Try one proof route and one serious attempt to break it. For each route, give the first step you cannot justify. If a proof needs a new assumption, display the changed statement beside the original.
>
> Keep a table of claims, evidence, gaps and next tests. Distinguish a written argument, a numerical experiment and a theorem actually checked by Lean. Cite the evidence for each status. End this round with one precise claim and the next check I can perform. Do not invent sources, successful runs or conclusions.

#### Prompt 01 filled in for this paper

> Work with me on this problem for graduate students in analysis. I want a proof or a precise counterexample. The question is adapted from the introduction and Corollary 2.2 of Vignon Oussa’s “What Time Reveals — Open Problems in Dynamical Sampling Posed by Akram Aldroubi”. Use the statement below as the problem data.
>
> Consider a bounded normal operator A on a complex separable Hilbert space. Use a fixed bounded Borel argument on the nonzero spectrum to define A^t, with A^0 = I and 0^t = 0 for t > 0. For a countable family G of sensors, suppose the integral over [0,T] of the sum over g in G of |(x,A^t g)|² lies between a‖x‖² and B‖x‖² for every x, where T > 0 and 0 < a ≤ B < ∞. Can we replace T by any finite L > 0 if the constants may change?
>
> Restate the claim with every quantifier and hypothesis. Separate the source’s wording from your interpretation. Tell me what the unknown is, what is observed and what must be recovered. Identify the smallest example that could disprove the claim.
>
> Try one proof route and one serious attempt to break it. For each route, give the first step you cannot justify. If a proof needs a new assumption, display the changed statement beside the original.
>
> Keep a table of claims, evidence, gaps and next tests. Distinguish a written argument, a numerical experiment and a theorem actually checked by Lean. Cite the evidence for each status. End this round with one precise claim and the next check I can perform. Do not invent sources, successful runs or conclusions.

### 02 · Try it on a thermometer

> On a rod [0,π] with zero endpoint temperatures, the temperature is
> u(x,t) = a exp(−t) sin(x) + b exp(−9t) sin(3x) + c exp(−4t) sin(2x).
> A single sensor reads u(π/2,t). Which coefficients can I recover from readings at two distinct times 0 ≤ s < t? Derive the two-by-two determinant. Give two states that agree initially and separate later, then two that agree at every time. What changes as t approaches s?

**Check your answer**

The reading is a exp(−t) − b exp(−9t). Compare (1,1,0) with (0,0,0), then (0,0,1) with (0,0,0). The determinant is exp(−9s−t) × [1 − exp(−8(t−s))], positive for s < t. Recovery of (a,b) becomes ill-conditioned as the times merge. The sensor never sees c.

[Rod.midpoint](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/Figures.lean#L30)  ·  [Rod.recover](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/Figures.lean#L15)  ·  [Pictures.peak](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/Pictures.lean#L9)

## 03–04  ·  Frame the problem

The article grew out of open problems posed by Akram Aldroubi. The author grouped them under seven headings. That organization is itself an editorial choice.

### 03 · Build a problem catalogue

> Read [authorized source] alongside [my notes]. For each question record the edition and page, a faithful paraphrase, variables, observations, target, assumptions and any known special case. Mark changes I have introduced. If you cannot inspect a page, leave its reference unverified. Propose an order in which the questions build on one another.

| Theme in the manuscript | What the reader needs to distinguish |
| --- | --- |
| Observation windows | Detection of each vector and a bound uniform over all vectors |
| Powers and frames | Completeness and stable sampling |
| Source recovery | The eventual profile and the transient input |
| Burst detection | Detecting a jump and estimating its time or amplitude |
| Nonlinear or phaseless data | Recovering the state and recovering a target from it |
| System identification | A generator in fixed coordinates and a change of basis |
| Visible spectra | The full system and the modes a probe can reveal |

### 04 · Compare the nearest published theorem

> Find the closest primary results for [claim]. Open the exact versions you cite. Compare their hypotheses and conclusions with mine, including endpoints, quantifier order and dependence of constants. Give the theorem number, page and stable link for every verified comparison. Separate a direct consequence, a possible extension and a claim whose novelty is still open. Tell me which missing source could change the assessment.

**A concrete comparison**

For Corollary 2.2, separate the earlier invertible self-adjoint case, the conjectured normal reductive case and the paper’s bounded normal case with a fixed bounded Borel argument. Keep the choice of argument explicit.

[Borel.normal_window](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/Borel.lean#L502)  ·  [Claim inventory](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/Results.json)

## 05–06  ·  Test the claim

Theorem 2.1 asks whether observing for a shorter time preserves a uniform estimate. A proof that every nonzero vector produces a signal settles only part of that question.

### 05 · Challenge the key inference

> Let U(t) be a semigroup of bounded operators on a complex Hilbert space, with U(0) = I, strongly measurable orbits and real analyticity in operator norm for t > 0. With countably many sensors g, let E_b(x) be the integral from 0 to b of the sum over g of |(x, U(t)g)|². Here ( , ) denotes the inner product.
>
> Assume a‖x‖² ≤ E_T(x) ≤ B‖x‖² for all x, where T > 0 and 0 < a ≤ B < ∞. For every finite L > 0 we want bounds of the same form, with constants allowed to depend on L. Test this argument. Analytic continuation shows that E_L(x) = 0 implies x = 0, so we have a positive lower frame bound. Locate the exact gap, supply an elementary counterexample to that inference and state the estimate a repair must prove.

**An answer worth keeping**

On ℓ², the map sending (x_n) to (x_n/n) for n ≥ 1 is injective. The unit vector e_n has image of norm 1/n. This refutes the inference from injectivity to a uniform lower bound. It leaves the theorem about analytic evolution open.

### 06 · Remove one hypothesis at a time

> Let U(t) be a semigroup of bounded operators on a complex Hilbert space, with U(0) = I, strongly measurable orbits and real analyticity in operator norm for t > 0. With countably many sensors g, let E_b(x) be the integral from 0 to b of the sum over g of |(x, U(t)g)|². Here ( , ) denotes the inner product.
>
> Assume a‖x‖² ≤ E_T(x) ≤ B‖x‖² for all x, where T > 0 and 0 < a ≤ B < ∞. For every finite L > 0 we want bounds of the same form, with constants allowed to depend on L.
>
> For the proposed replacement take U(t)f(r) = f(r−t mod 1) on L²(ℝ/ℤ), with normalized Lebesgue measure.
>
> Replace positive-time analyticity by strong continuity. Test translations on the unit circle with sensors forming an orthonormal basis on the first half, extended by zero. Express the integrated energy as a weighted spatial norm. Treat L < 1/2, L = 1/2 and L > 1/2 separately. At the endpoint distinguish a weight positive almost everywhere from a weight bounded away from zero.

**What happened**

In Proposition 2.3 the frame property holds exactly for L > 1/2. At equality the weight approaches zero near one endpoint. This identifies a limit of the proposed generalization.

[Circle construction](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/HalfCircle.lean#L324)  ·  [Line construction](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/FrameExtensions.lean#L251)

## 07–08  ·  A worked argument

Try this after the failed inference in prompt 05. The key move is to continue an operator-valued map while retaining control over every unit vector.

### 07 · Build the missing argument

> Let U(t) be a semigroup of bounded operators on a complex Hilbert space, with U(0) = I, strongly measurable orbits and real analyticity in operator norm for t > 0. With countably many sensors g, let E_b(x) be the integral from 0 to b of the sum over g of |(x, U(t)g)|². Here ( , ) denotes the inner product.
>
> Assume a‖x‖² ≤ E_T(x) ≤ B‖x‖² for all x, where T > 0 and 0 < a ≤ B < ∞. For every finite L > 0 we want bounds of the same form, with constants allowed to depend on L.
>
> The analysis operator J maps x to the coefficients (x, U(t)g) in L²([0,b], ℓ²(G)). The symbol * denotes the adjoint and G is the set of sensors.
>
> For Theorem 2.1, take 0 < L < T and set b = L/2. Let J analyze the sensors on [0,b], F(s) = J U(s)* and p(x) = √E_L(x). Regard the spaces as real for analyticity. Define D to be the linear space of operators V satisfying ‖Vx‖ ≤ K p(x) for some K independent of x.
>
> Show that F(s) is in D for 0 < s < b. Apply the analytic identity theorem to the quotient by the operator-norm closure of D. State exactly what this gives. Cover [0,T] by finitely many translates and recover a bound uniform in x. Handle s = 0 separately. Do not assume a pointwise bound on the sensor sum.

### 08 · Ask for an independent referee report

> Let U(t) be a semigroup of bounded operators on a complex Hilbert space, with U(0) = I, strongly measurable orbits and real analyticity in operator norm for t > 0. With countably many sensors g, let E_b(x) be the integral from 0 to b of the sum over g of |(x, U(t)g)|². Here ( , ) denotes the inner product.
>
> Assume a‖x‖² ≤ E_T(x) ≤ B‖x‖² for all x, where T > 0 and 0 < a ≤ B < ∞. For every finite L > 0 we want bounds of the same form, with constants allowed to depend on L.
>
> Proof sketch for the short-window lower bound
>
> For Theorem 2.1, take 0 < L < T and set b = L/2. Let J analyze the sensors on [0,b], F(s) = J U(s)* and p(x) = √E_L(x). Regard the spaces as real for analyticity. Define D to be the linear space of operators V satisfying ‖Vx‖ ≤ K p(x) for some K independent of x. The analysis operator J maps x to the coefficients (x, U(t)g) in L²([0,b], ℓ²(G)). The symbol * denotes the adjoint and G is the set of sensors.
>
> 1. Pass to the quotient
> The shifted interval lies in [0,L] when 0 ≤ s < b. Hence K = 1 works there. The quotient map kills F on an open interval and therefore for every positive s. This gives membership in the closure of D. At zero, direct interval containment suffices.
>
> 2. Use the finite cover
> Take m = ceil(T/b) shifts s_j = jb for j = 0, …, m−1. For any unit x, some shifted observation has norm at least c = √(a/m). Which shift works may depend on x.
>
> 3. Choose approximations before choosing x
> Approximate each F(s_j) within c/2 in operator norm by a member of D with constant K_j. With K = 1 + Σ K_j we obtain c ≤ c/2 + K p(x), so E_L(x) ≥ (c/(2K))² on the unit sphere. Homogeneity gives the full lower bound.
>
> Review this proof line by line. Where is norm analyticity used? Which constant could secretly depend on the test vector? Check the sum of sensor integrals, closure versus membership, L ≥ T and the upper bound for arbitrary L. Return a table of justified steps, missing lemmas and proposed repairs. Quote the line each objection concerns.

[Analytic continuation](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/Progress.lean#L163)  ·  [Formal endpoint](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/AnalyticWindow.lean#L52)

## 09–10  ·  Write the paper

A reader can understand the fixed thermometer before encountering an observation operator. Use the example to motivate the theorem, then give the theorem its own precise proof.

### 09 · Plan a survey with original results

> My audience is [readers] and the venue asks for [format]. Use [source map], [results table] and [worked examples] to propose an outline. For each section give the opening question, what is already known, our exact contribution, its hypotheses, an example and a limitation. Label each item as background, new result, application or open direction. Flag any unsupported priority claim. End with a paragraph listing the questions that remain open.

### 10 · Write and then check the opening

> Use the rod [0,π] and the midpoint measurement u(π/2,t) = a exp(−t) − b exp(−9t). The term c exp(−4t) sin(2x) is always zero at this sensor.
>
> Consider a bounded normal operator A on a complex separable Hilbert space. Use a fixed bounded Borel argument on the nonzero spectrum to define A^t, with A^0 = I and 0^t = 0 for t > 0. For a countable family G of sensors, suppose the integral over [0,T] of the sum over g in G of |(x,A^t g)|² lies between a‖x‖² and B‖x‖² for every x, where T > 0 and 0 < a ≤ B < ∞. Can we replace T by any finite L > 0 if the constants may change?
>
> Draft two possible introductions using my approved material. Start one with the sensor that cannot see the sin(2x) term. Start the other with the question “How long must we observe?” In each, lead from the example to a precise statement of the observation-window problem. Explain the difference between detecting a signal and estimating it stably. Keep my notation and voice. Do not invent personal recollections, quotations, acknowledgments or claims of priority.
>
> Then write an abstract of at most 160 words. For each sentence, identify the theorem, example or source that supports it. Put unsupported sentences in a separate list for me to decide about.

**A possible opening for the exercise**

At the midpoint of a heated rod, two modes can cancel at the first reading. At a later reading they decay at different rates and the cancellation disappears. A third mode is zero at the sensor for all time. Which unknowns can a longer observation reveal?

**A revision test**

Ask whether changing the noun “profile” to “input” would change the claim. Example 4.4 has an identifiable limiting profile and an ambiguous transient. A smoother sentence that merges the two would be false.

[Example 4.4](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/CoordinateExamples.lean#L38)  ·  [Indistinguishable data](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/Progress.lean#L690)

## 11–12  ·  Formalize in Lean 4

An earlier audit marked Theorem 2.1 partial. A transfer result was available under extra inputs. The remaining task was to derive those inputs from the assumptions in the article.

### 11 · Translate the claim before proving it

> Place [paper statement] beside the full Lean type of [candidate declaration]. Expand definitions until the assumptions and conclusions can be compared. Map each quantifier, scalar field, index type, interval, regularity condition and constant. Find anything the code assumes that the paper must prove. Identify weaker conclusions and any equivalent reformulation that needs a mathematical bridge. Return a proposed final Lean statement and a list of missing lemmas. Stop before changing the target.

| Theorem 2.1 | Evidence to request |
| --- | --- |
| Earlier result | The transfer step uses an adjoint evolution and locally integrable sensor energies. |
| Missing step | Obtain integrability at zero from the initial upper bound. Use continuity away from zero. Justify analyticity of the adjoint over the reals. |
| Final declaration | Sampling.Window.transfer starts from the forward evolution and initial integral frame bounds. It concludes the bounds for every L > 0. |

### 12 · Implement just the missing step

> Use the pinned Lean and Mathlib versions. Read nearby proofs and check the exact signatures of imported lemmas. Implement the smallest missing lemma and connect it to the intended final theorem. Work in a separate copy. Use no sorry, admit, new axiom or assumption equivalent to the goal. Run Lean. On failure, report the first error and current goal, repair one cause and rerun. Return the changed file, declaration, command, actual result and any gap still open. If you cannot execute the check, mark the attempt untested.

**Inspect the endpoint in a scratch file after building the project**

```lean
import AnalyticWindow
#check @Sampling.Window.transfer
#print axioms Sampling.Window.transfer
```

[Window.integrable](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/AnalyticWindow.lean#L27)  ·  [Window.transfer](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/AnalyticWindow.lean#L52)  ·  [Transfer lemma](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/Progress.lean#L1914)

## 13–14  ·  Track progress

The workbook tracked 47 numbered items, 18 supplementary arguments or figures, and one numerical entry. The table below reconstructs the counts from the saved inventories.

| What was counted | Initial audit | Version 8 | Version 9 |
| --- | --- | --- | --- |
| Numbered results / 37 | 26 | 37 | 37 |
| Examples / 5 | 0 | 0 | 5 |
| Remarks / 5 | 1 | 1 | 5 |
| Other arguments and figures / 18 | 7 | 7 | 18 |
| Lean theorems and lemmas | 668 | 700 | 898 |

**Why the arithmetic matters**

The first pass closed 11 numbered results. The next review covered four more remarks, five examples and eleven other items. The remaining numerical entry records 23 checks. The 898 declarations include supporting lemmas and comparisons of saved values.

### 13 · Create the progression table

> Enumerate each numbered theorem, proposition, lemma, corollary, example and remark in [source]. Add separate rows for claims in captions and alternative proofs. Give each row an ID, page, precise claim, status, Lean name, file and line, supporting log, scope difference and next action. Use written, partial, matched or numerical. Reserve matched for a checked formal counterpart whose assumptions and conclusion have been compared with the paper. Count each paper row once. Report declaration totals separately.

### 14 · Work through the remaining results

> Freeze the open IDs in [table]. For each, explain the precise missing implication. Work in dependency order. Update a row only after checking the proof and its correspondence with the printed claim. Preserve the previous status, the evidence and the reason for each change. Recompute totals after every batch. If one argument stalls, leave it open and continue with independent items.

**The eleven IDs in this project**

2.1, 3.4, 3.6, 4.3, 4.6, 4.10, 4.12, 5.3, 5.7, 6.1, 8.3. A reader can use any one of these as a small replication exercise.

#### A row to adapt in a spreadsheet

The example is tab-separated. Replace its contents for your first claim.

```tsv
ID	Page	Claim	Previous status	Current status	Lean declaration	File and line	Evidence	Scope difference	Next check
2.1	4	Integral frame bounds on one window imply bounds on every finite positive window	partial	matched	Sampling.Window.transfer	AnalyticWindow.lean#L52	Version 9, Results.json and checks/Replay.txt	The paper assumes U(0) = I. The formal theorem needs no separate identity hypothesis at zero.	Compare the argument for countably many sensors with the definition of IntegralFrame.
```

[Final inventory](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/Results.json)  ·  [Index of 898 declarations](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/Theorem-index.md)  ·  [Supplementary review](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/Supplement.md)

## 15–16  ·  Examples and computation

Example 8.8 separates an exact rank theorem from an inequality about two stored matrices. These require different evidence even when the answers appear on the same line.

### 15 · Turn examples, remarks and figures into claims

> Read every example, remark, alternative proof and caption in [section]. Extract the smallest proposition that expresses its mathematical content. Give the witness and verify each hypothesis. For a threshold, test below, at and above equality. For a figure, prove the property it illustrates independently of the drawing. Separate explanatory prose from claims that need a check. Record partial coverage whenever a general statement has only a special-case proof.

| Question | What the evidence establishes in Example 8.8 |
| --- | --- |
| Exact algebra | The mixed Hankel matrix has rank three. The proof uses the structure of the model. |
| Saved numerical run | For two recorded complex 3 × 3 matrices, the Frobenius norm of the difference is below 10⁻¹⁰. |
| Unresolved by that run | An error bound for arbitrary floating-point singular value decompositions would require separate analysis. |

### 16 · Make the numerical claim reproducible

> For λ = −0.07 + 0.35i and μ = λ + 2πi, the signal is y(t) = (1 + 0.4t) exp(λt) + 0.7 exp(μt). At integer times the exponentials coincide. Sampling also at multiples of √2 separates the two modes.
>
> For a concrete experiment use Example 8.8 and its comparison of two saved 3 × 3 matrices. The project containing the numerical scripts is available at https://github.com/vigvig1982/iwota-dynamical-sampling-lean/archive/67ab44f675c14923b7f127dfdaace13119a575ec.zip
>
> For [experiment], save the inputs, software versions, tolerance, raw outputs and script. For the two complex matrices, preserve all 18 real and imaginary components of each as exact rational values of the stored numbers. Generate the comparison in Lean. Rerun the experiment separately and compare transcripts. Say which statements are exact mathematics, which are inequalities on saved inputs and which would need a numerical error analysis. Do not silently replace a failed run.

[Exact rank](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/JordanExample.lean#L57)  ·  [Saved comparison](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/Recorded.lean#L34)  ·  [Python examples](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/numerical/examples.py)

## 17–18  ·  Audit the evidence

The commands in prompt 17 belong to this project. For another repository, inspect its own verification scripts. Keep each command’s output and label which checks you actually ran.

### 17 · Reproduce the public project

> Obtain version 9 at commit 67ab44f of the IWOTA Lean repository. Work in a clean directory. Read the README and inspect the scripts first. Check the recorded file hashes and pinned versions. Distinguish a recorded audit, a compilation from source, a kernel replay, a dependency check and a numerical rerun. For each command record the version, exit status and evidence. Report missing dependencies or failed checks. Do not mark unexecuted steps successful.
>
> Project files for version 9
> https://github.com/vigvig1982/iwota-dynamical-sampling-lean/archive/67ab44f675c14923b7f127dfdaace13119a575ec.zip
>
> Project root   /   Lean 4.28.0 and Mathlib v4.28.0   /   Python with NumPy
> python audit.py --recorded
> lake exe cache get
> lake build
> lake env lean --run checks/Replay.lean
> lake env lean --run checks/Dependencies.lean
> lake env lean checks/AllResults.lean
> python audit.py
> python numerical/verify_inputs.py
> python numerical/examples.py

**Read the outputs carefully**

The first command compares stored records without invoking Lean. The archived kernel replay covered 870 theorems and 28 lemmas in 69 modules. The recorded dependencies were confined to propext, Classical.choice and Quot.sound. The numerical rerun is a separate experiment.

### 18 · Ask a skeptical reviewer

> Try to disprove the sentence “All results are fully Lean certified.” Inspect the declarations for placeholders, extra axioms and stronger assumptions. Compare printed claims with the actual Lean types. Identify every mathematical step that still relies on human interpretation. State what was rebuilt and what was replayed. End with the strongest accurate two-sentence description the evidence supports.

**One place to look**

For Theorem 6.5 the formal result concerns the squared stability constant. The paper takes the nonnegative square root. The correspondence needs that short mathematical explanation.

[Build instructions](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/README.md)  ·  [Replay record](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/checks/Replay.txt)  ·  [Dependencies](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/checks/Dependencies.txt)  ·  [Theorem 6.5](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/Progress.lean#L5484)

## 19–20  ·  Write Appendix A

A useful verification appendix names the claim, shows where to inspect it and identifies the remaining judgment. A total count cannot do this work on its own.

### 19 · Draft the verification appendix

> Use the current claim table, exact Lean types and audit records to draft Appendix A. Begin with the scope and the tested software versions. Organize entries by paper section. For each result give one opening declaration, what it proves, and any translation from the formal version to the printed statement. Separate the mathematical examples, selected supplementary arguments and recorded computations. End with reproduction commands. Reconcile every total against the current manuscript, using the previous appendix only for style.

**An example of appropriately limited language**

The Lean kernel replayed 898 theorem and lemma declarations in 69 modules. The paper identifies formal counterparts for all 37 numbered results. Comparing the formal assumptions and conclusions with the printed statements remains a mathematical task.

### 20 · Link the sources and check the finished PDF

> Starting from [verified commit], map each cited Lean name to its file and actual declaration line. Resolve omitted namespaces explicitly. Refuse ambiguous matches. In the abstract link the public project. In Appendix A print the repository address and add commit-specific links to the ZIP, declaration index, transcript and individual source lines. Compile the LaTeX and inspect the resulting PDF annotations. Check page references, figures and copyable commands, including literal double hyphens. Report missing targets and provide the editable source.

**A link worth testing**

Theorem 2.1 leads to Sampling.Window.transfer on line 52 of AnalyticWindow.lean. The linked appendix points to 308 theorems and lemmas and six further definition or namespace locations. The complete index lists all 898 proof declarations.

**Link pattern for a named proof**

```text
https://github.com/[owner]/[repo]/blob/[full-commit]/[file].lean#L[line]
```

[Test the source link](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/AnalyticWindow.lean#L52)  ·  [Declaration index](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/Theorem-index.md)  ·  [Verification transcript](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/verification.txt)

## 21–22  ·  Share the work

Readers need a version they can identify, a way to reproduce it and a statement of its limits. Keep working correspondence, draft papers and local paths out of public files.

### 21 · Prepare a release without publishing it

> Assemble [approved files] in a clean directory. Include pinned dependencies, proof sources, an index, audit records, numerical scripts, example data, checksums and a README. Exclude private material, credentials, cached builds and obsolete drafts. Compare each file with the checked version, including line endings. Verify the files again after a test checkout.
>
> Compare a code repository, a versioned archive with a DOI and a preprint supplement for this project. Check the venue’s current requirements in primary sources. List any decisions about permission, license, authorship and distribution for the author. Prepare a release plan. Do not publish files or choose a license.

### 22 · Draft the proceedings message

> Use [invitation] and [verified manuscript] to draft a short, unsent message to the intended editor or organizer. Identify the paper, the survey component and one original result with its precise scope. Give the tested proof link. Ask for the submission route and template only if the invitation leaves them open. Identify the correct PDF by title, date and opening page. Preserve the author’s voice and keep correspondence private. Do not claim submission, acceptance or a DOI without evidence.

**A final question for the author**

If a reader opens any result at random, can they move from the paper to the formal statement, identify every extra assumption and tell which check was actually run? Try this with a claim you did not formalize yourself.

**What this guide documents**

The case study is Vignon Oussa’s “What Time Reveals — Open Problems in Dynamical Sampling Posed by Akram Aldroubi” for IWOTA 2026. The worked prompts were prepared with AI assistance for teaching and reuse. The public proof files are identified by version 9, commit 67ab44f. The workflow makes no claim that all seven broad research questions have been settled.

[Public repository](https://github.com/vigvig1982/iwota-dynamical-sampling-lean)  ·  [Version 9 ZIP](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/archive/67ab44f675c14923b7f127dfdaace13119a575ec.zip)  ·  [Claim inventory](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/Results.json)  ·  [Audit record](https://github.com/vigvig1982/iwota-dynamical-sampling-lean/blob/67ab44f675c14923b7f127dfdaace13119a575ec/audit.json)

## Seven original requests

These are seven requests in the author’s own words. The notes below each one explain how to turn the request into a task another researcher can check.

> did you certify all of it?

State what “all” includes. Count paper results separately from Lean declarations. See prompts 13–14.

> Give me a progression table of what has been certified and what is left to be certified

Keep a row for every claim, including the ones still missing a proof. See prompts 13–14.

> Go ahead and certify the remaining 11 results in Lean and update the progression table as you go.

Freeze the list, isolate the missing steps and record a check before changing a row. See prompts 11–12.

> Go ahead and certify the remaining examples, remarks and supplementary arguments in Lean and update the progression table as you go.

Extract the mathematical claim from each example, caption and remark. See prompts 15–16.

> Go ahead and update Appendix A of the manuscript to reflect the latest Lean certification results and save the revised manuscript in the same Dropbox folder.

Regenerate the appendix from the checked inventory. Test the links in the PDF. See prompts 19–20.

> First I want to make sure that all results are fully Lean certified. Correct?

Ask a second reviewer to find a mismatch between a printed claim and its Lean type. See prompts 17–18.

> can we upload the lean files on github?

Separate the public proof project from working files. Check a fresh copy. See prompts 21–22.

The seven quotations come from the available conversation. The full wording of the early research sessions was unavailable. The 22 working prompts were reconstructed for teaching from the discussion, manuscript, progress tables and Lean files.

Prepared with AI assistance. The proof project used here is version 9, commit 67ab44f675c14923b7f127dfdaace13119a575ec.
