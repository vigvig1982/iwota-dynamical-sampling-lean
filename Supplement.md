# Supplementary proof review

Revision 9 matches 20 of the 21 entries previously outside the formal coverage. The numerical illustration is reported separately. All 37 numbered results have formal matches. See [the complete inventory](Results.json) for the 66 entries, including the numerical illustrations.

## 4.2 · Fourier coordinates versus time rows

**Matched** · Manuscript p. 15 · Verified 14:09:39 local time

Two iterations give the constant pair. The negative-frequency resolvent selects the line through (−1,1). The constant row lies off that line and its negative-frequency coefficient vanishes.

Exact two-dimensional complex example with constant input.

[`Coordinates.fourier`](CoordinateExamples.lean#L15)

## 4.4 · Transient hidden by the initial state

**Matched** · Manuscript p. 16 · Verified 14:09:39 local time

Solving the resolvent equation gives (u/z,0) and unit gain on the circle. The two possible initial inputs still have the same complete observation record.

Unit gain for the periodic profile is compatible with loss of the transient.

[`Coordinates.transient`](CoordinateExamples.lean#L38) · [`transient_ambiguity`](Progress.lean#L690)

## 7.3 · Coordinate interchange

**Matched** · Manuscript p. 34 · Verified 14:09:39 local time

The probe and the sensor distinguish both coordinates at times 0 and 1. Swapping coordinates changes the group and preserves the observed probe at all times.

The reachable span and observation tests are exact over the complex numbers.

[`Coordinates.interchange`](CoordinateExamples.lean#L62)

## 8.5 · Two silent axes

**Matched** · Manuscript p. 37 · Verified 14:11:55 local time

Expanding the product yields four strictly ordered frequencies with nonzero coefficients. The exact sine-product magnitude holds on the mixed grid for all integer indices.

Take r = √2 for the paper. The earlier proof establishes strict positivity off the axes for nonnegative indices.

[`Pictures.mixed`](Pictures.lean#L61) · [`Pictures.simple_modes`](Pictures.lean#L75) · [`Grid.visible`](Figures.lean#L75)

## Fig. 1 · Midpoint thermometer

**Matched** · Manuscript p. 2 · Verified 14:11:55 local time

The derivative changes sign at (log 9)/8. Every other real time has strictly smaller midpoint reading for the two unit modes.

The proof concerns the exact peak. Decimal plot values are numerical illustrations.

[`Pictures.peak`](Pictures.lean#L9) · [`Rod.midpoint`](Figures.lean#L30) · [`Rod.recover`](Figures.lean#L15)

## 4.9 · Unbounded frequencies and aliasing

**Matched** · Manuscript p. 21 · Verified 14:13:43 local time

The vector Fourier response of the zero-extended impulse kernel vanishes at infinity. The exact scalar gain has no positive uniform lower bound on an unbounded band. Compensated harmonics coincide at every grid time.

The Fourier integral uses angular frequencies. The scalar counterexample uses gain 1/(1+iω).

[`High.decay`](Unbounded.lean#L13) · [`High.aliasing`](Unbounded.lean#L35) · [`High.no_uniform_gain`](Unbounded.lean#L26) · [`High.unit`](Unbounded.lean#L11) · [`ProfileFigure.magnitude`](Dense.lean#L93)

## 8.7 · Instability at high frequencies

**Matched** · Manuscript p. 40 · Verified 14:13:43 local time

At every fixed finite set of times there are arbitrarily large angular frequencies with records arbitrarily close to the constant record. They agree exactly on the first clock.

The theorem covers finite mixed rectangles by choosing the finite index set to be the product of the two index ranges.

[`High.unstable`](Unbounded.lean#L53)

## §6.6 · Complex intensity measurements

**Matched** · Manuscript p. 33 · Verified 14:14:23 local time

Matrix multiplication expands the difference of the two intensities. Vanishing measured differences determine the projected factors up to one common unit phase, including zero. A lower bound c gives Frobenius error at most 2ε/c for two fits.

The stability estimate is for lifted matrices. The measurement norm is the supremum over finitely many detectors.

[`LiftedData.criterion`](LiftedData.lean#L31) · [`LiftedData.stability`](LiftedData.lean#L46) · [`LiftedData.measure`](LiftedData.lean#L22)

## §5 · From grid readings to residuals

**Matched** · Manuscript p. 23 · Verified 14:16:06 local time

Splitting the mild solution cancels the initial state and earlier events. The adjoint sensor gives the exact residual with noise at most 2σ and the correct half-open bin.

Use any finite event list through the right endpoint. The convolution integrals on the indicated intervals must exist.

[`Pulse.paired`](PulseReadings.lean#L66) · [`Pulse.split`](PulseReadings.lean#L16)

## §5.1 · Detection and amplitude estimation

**Matched** · Manuscript p. 24 · Verified 14:16:22 local time

An order statistic for each component gives the stated complex error bound. The activity thresholds, midpoint guarantee, propagated sensor error and approximate amplitude fit all satisfy the paper’s bounds.

The detector uses a strict clean majority. The amplitude estimate assumes the inverse is Lipschitz on its range and the fit is within τ of optimal.

[`Median.med`](BurstMedian.lean#L9) · [`Median.components`](BurstMedian.lean#L40) · [`Median.activity`](BurstMedian.lean#L66) · [`Median.midpoint`](BurstMedian.lean#L76) · [`Median.amplitude`](BurstMedian.lean#L80) · [`Median.sensor`](BurstMedian.lean#L92)

## §5.4 · Suppression of smooth backgrounds

**Matched** · Manuscript p. 25 · Verified 14:17:30 local time

The kth difference commutes with the bin integral. A local derivative bound B yields M‖g‖β^(k+1)B. The noise adds at most 2^(k+1)σ and the signed difference recovers the isolated bin to within their sum.

The next k bins must be inactive. The sensor lemma supplies the required norm bound for the composed semigroup and measurement.

[`Background.estimate`](Background.lean#L63) · [`Background.sensor`](Background.lean#L99) · [`Background.integrate`](Background.lean#L43)

## 3.2 · Integer blocks without natural density

**Matched** · Manuscript p. 10 · Verified 14:18:30 local time

The blocks satisfy the count on [R,8R]. Exact cardinalities between endpoints yield subsequential densities 2/3 and 1/3, ruling out natural density.

Each integer block includes both endpoints. The count stays constant throughout the intervening gap.

[`Density.limits`](Densities.lean#L73) · [`Density.size`](Densities.lean#L51) · [`Density.gap`](Densities.lean#L36) · [`Density.window`](Densities.lean#L13)

## §4.7 · Nuisance variables and sparse mixtures

**Matched** · Manuscript p. 22 · Verified 14:19:29 local time

Projection preserves exactly the feasible lower bounds even for a nonclosed nuisance range. Each positive bound c is equivalent to a decoder with constant 1/c. Sparse secants and all restrictions to 2r columns have exactly the same lower bounds.

The column theorem gives the optimal constant by equality of the admissible lower bounds. Use the Euclidean coefficient norm for singular values.

[`Nuisance.eliminate`](Nuisance.lean#L11) · [`Nuisance.decoder`](Nuisance.lean#L35) · [`Nuisance.differences`](Nuisance.lean#L60) · [`Nuisance.column_bounds`](Nuisance.lean#L86) · [`linear_recovery`](Progress.lean#L2311)

## §3.1 · One time set, two spectra

**Matched** · Manuscript p. 11 · Verified 14:22:44 local time

Both spectra satisfy uniform Carleson separation. The first meets every scaled count. All sufficiently late windows for the second are empty, and the formal counting theorem gives opposite frame conclusions.

R starts at 4 and is squared at each step. The comparison uses the same integer sampling set and the stated weights in each case.

[`Separated.comparison`](Separation.lean#L198) · [`Separated.geometry`](Separation.lean#L115) · [`Separated.empty`](Separation.lean#L170) · [`Separated.full`](Separation.lean#L150)

## §4.3 · Nominal period with persistent errors

**Matched** · Manuscript p. 16 · Verified 14:25:09 local time

The tail estimate gives the claimed upper limit for persistent input and output errors. Two nominal profiles can cancel identically. The square-root phase has vanishing fixed-lag differences but no limiting period.

The state is the deviation from the periodic solution. The decoder uses the established block gain √N/α. The upper limit is expressed by eventual bounds at every positive slack.

[`Nominal.persistent`](Nominal.lean#L164) · [`Nominal.ambiguity`](Nominal.lean#L202) · [`Nominal.slow`](Nominal.lean#L23) · [`Nominal.no_profile`](Nominal.lean#L84) · [`Profile.sharp`](Profile.lean#L103)

## 8.8 · One collision and one Jordan chain

**Matched** · Manuscript p. 40 · Verified 14:31:47 local time

Lean proves rank three, both joint-kernel sequences, alias rejection and the model logarithm. It also bounds the Frobenius difference of the two recorded 3 × 3 matrices by 10⁻¹⁰.

The comparison uses the exact binary entries of this run. It makes no claim about the accuracy of arbitrary floating-point SVD calculations.

[`Recorded.frobenius`](Recorded.lean#L34) · [`JordanExample.rank_three`](JordanExample.lean#L57) · [`JordanExample.fold`](JordanExample.lean#L20) · [`JordanExample.kernels`](JordanExample.lean#L160) · [`JordanExample.finite_log`](JordanExample.lean#L187) · [`JordanExample.coordinate`](JordanExample.lean#L100)

## §3.5 · Same radii, different phases

**Matched** · Manuscript p. 13 · Verified 14:40:50 local time

For any admissible r, the two equal-radius modes collide at even times. Replacing −r by ir gives two-sided bounds with the full dyadic tail. Lean proves separation for both tails and the 7/12 ratio.

The estimate uses normalized tail coordinates and absorbs nonzero mode weights into the two scalar coordinates. Successive differences prove the frame bounds directly.

[`Phases.comparison`](Phases.lean#L308) · [`Phases.distinct`](Phases.lean#L272) · [`Phases.tail`](Phases.lean#L95) · [`Phases.range_t`](Phases.lean#L88) · [`Phases.covered`](Phases.lean#L123) · [`Phases.basis`](Phases.lean#L159)

## Prop. 2.3 · Alternative proof on the circle

**Matched** · Manuscript p. 7 · Verified 14:42:24 local time

The translating half-circle has a countable orthonormal sensor basis. Its full-period energy is exactly half the signal energy. The lower frame bound holds precisely for L > 1/2.

Uses the probability Haar measure on ℝ/ℤ. Complementary translates give the overlap estimate. The endpoint follows from missed shorter records and the energy bound.

[`HalfCircle.threshold`](HalfCircle.lean#L324) · [`HalfCircle.basis`](HalfCircle.lean#L290) · [`HalfCircle.coefficients`](HalfCircle.lean#L311) · [`HalfCircle.period`](HalfCircle.lean#L165) · [`HalfCircle.invisible`](HalfCircle.lean#L195) · [`HalfCircle.obstruction`](HalfCircle.lean#L238)

## Thm. 7.1 · Alternative generator perturbation proof

**Matched** · Manuscript p. 34 · Verified 14:46:36 local time

Both failures of minimality give different strongly continuous evolutions with identical data. Lean proves both Duhamel identities, the generator shift for the rank-one case, the factorial bound and convergence of the perturbation series.

The rank-one perturbation is chosen so that K T(t) K = 0. The series then stops after the first correction. Zero data use exponential rescaling and both scalar identities.

[`Duhamel.reach`](Duhamel.lean#L307) · [`Duhamel.observe`](Duhamel.lean#L324) · [`Duhamel.both`](Duhamel.lean#L155) · [`Duhamel.graph`](Duhamel.lean#L182) · [`Duhamel.scale_both`](Duhamel.lean#L275) · [`Duhamel.factorial`](Duhamel.lean#L347) · [`Duhamel.converges`](Duhamel.lean#L378)

## 2.4 · Unbounded logarithm and simple spectrum

**Matched** · Manuscript p. 7 · Verified 14:50:40 local time

Lean constructs a unitary group with a simple spectrum at time one and an unbounded measurable argument on that spectrum. The same sensors give bounds 1/5 and 1 on [0,1] and no lower bound for 0 < L < 1/2.

The proof controls modulated signals by their Fourier coefficients and dominated convergence. The lower bound 1/5 suffices and is not claimed to be optimal.

[`Branch.counterexample`](Branch.lean#L470) · [`Branch.choose`](Branch.lean#L147) · [`Branch.measurable_angles`](Branch.lean#L413) · [`Branch.eigenline`](Branch.lean#L176) · [`Branch.branch`](Branch.lean#L109) · [`Branch.group`](Branch.lean#L116) · [`Branch.continuous`](Branch.lean#L246) · [`Branch.sensor_error`](Branch.lean#L271) · [`Branch.long`](Branch.lean#L279) · [`Branch.decay`](Branch.lean#L367) · [`Branch.short`](Branch.lean#L390)

## App. A · Numerical illustrations

**Numerical** · Manuscript pp. 49–50 · Verified 14:52:10 local time

The 23 Python tests passed. Lean verifies exact comparisons of saved scalar outputs for every illustration. It also checks the eight complex moment errors and the generator matrix difference.

Snapshots.lean checks the 23 recorded comparisons. These proofs cover the captured outputs. The simulations, quadrature, SVD and floating-point algorithms retain numerical status.

[`Snapshots.constant_input`](Snapshots.lean#L11) · [`Snapshots.cyclic_grid`](Snapshots.lean#L41) · [`Snapshots.observer_steps`](Snapshots.lean#L105) · [`Snapshots.periodic`](Snapshots.lean#L150) · [`Snapshots.windows`](Snapshots.lean#L156) · [`Recorded.moment_errors`](Recorded.lean#L61) · [`Recorded.singular_values`](Recorded.lean#L85) · [`Recorded.block_values`](Recorded.lean#L88) · [`Recorded.fitted_times`](Recorded.lean#L92) · [`Recorded.measured`](Recorded.lean#L95) · [`Recorded.observer`](Recorded.lean#L101) · [`Recorded.frobenius`](Recorded.lean#L34)
