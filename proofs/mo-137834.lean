import OMAStatements.S_mo_137834
import Mathlib

/-!
# Obtaining a pointwise bound on the convolution of two singular measures

[MO 137834](https://mathoverflow.net/questions/137834) by Giuseppe Negro (CC BY-SA).
Credit: @tangledlevels
See also T. Tao,
[A sharp bilinear restriction estimate for paraboloids](https://arxiv.org/pdf/math/0210084v2),
Lemma 4.1 and Section 7, equation (35).

## Statement and conventions

The proof establishes the submitted statement. It gives an integrable density for
the convolution on every Borel set, identifies its spacetime Fourier transform pointwise
with the product of the two waves, and bounds its support and magnitude everywhere.
`opposite_packets` proves the stronger bound `C₁ R^(1/2)` for any antipodal unit velocities.
We take the support constant `5 c₀` and the threshold `max 1 ((2 c₀)^2)`.

The lift parametrizes the paraboloid by spatial frequency. The reference measure is the
image of Lebesgue measure, so the smooth factor `√(1 + ‖ξ‖²)` for Euclidean surface measure
can be absorbed into the amplitudes. These are smooth on all of Euclidean space and
supported on closed caps. We use the paper's positive exponential with the imaginary
unit, the decay hypothesis on `R/2 ≤ t ≤ R`, and the open Euclidean spacetime ball.

## Proof

* At time `R/2`, the wave is the inverse Fourier transform of the amplitude times a phase.
  Integrating the spatial estimate with `N = n + 1` and inverting gives the uniform bound
  `D R^(n/4)`. Here `D` depends only on the dimension and `K (n + 1)`.
* Write `r = R^(-1/2)`. Fix the spatial sum `z = x + y` and move the frequencies to
  `x + t • v` and `y - t • v`. On the caps, the time frequency drops at least as fast
  as `t` increases. Its inverse on the slice is 1-Lipschitz and cannot increase length.
* Average these slices over `0 ≤ t ≤ r`. Translation invariance gives `r` times the
  original fiber volume. In the other integration order the base points lie in a ball
  of radius `(c₀ + 1) r`, giving a factor proportional to `r^n / r` after division.
  This works for `n = 1` as well. Multiplication by the two amplitude bounds leaves
  exactly the power `R^(1/2)`.
* The resulting measure inequality bounds the Radon–Nikodym derivatives of the
  positive and negative real and imaginary parts. Truncate on exceptional null sets,
  cut off to the support ball, and extend the set integral identity to exponential tests
  by dominated convergence. The exponential factors and Fubini give the wave product.
-/

open MeasureTheory
open scoped RealInnerProductSpace Topology

noncomputable section

namespace Mo137834

variable {E : Type*} [NormedAddCommGroup E]

def sumLift (x y : E) : ℝ × E := (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / 2, x + y)

private theorem norm_square_close {x v : E} {δ : ℝ} (hv : ‖v‖ = 1)
    (hδ : δ ≤ 1) (hx : ‖x - v‖ ≤ δ) : |‖x‖ ^ 2 - 1| ≤ 3 * δ := by
  have hd := (abs_norm_sub_norm_le x v).trans hx
  rw [hv] at hd
  have hxmax : ‖x‖ + 1 ≤ 3 := by
    have := (le_abs_self (‖x‖ - 1)).trans hd
    linarith
  have h₀ : 0 ≤ ‖x‖ + 1 := by positivity
  rw [show ‖x‖ ^ 2 - 1 = (‖x‖ - 1) * (‖x‖ + 1) by ring, abs_mul, abs_of_nonneg h₀]
  exact (mul_le_mul hd hxmax h₀ ((norm_nonneg _).trans hx)).trans_eq (mul_comm _ _)

theorem coordinates {x y v : E} {δ : ℝ} (hv : ‖v‖ = 1)
    (hδ : δ ≤ 1) (hx : ‖x - v‖ ≤ δ) (hy : ‖y + v‖ ≤ δ) :
    |(sumLift x y).1 + 1| ≤ 3 * δ ∧ ‖(sumLift x y).2‖ ≤ 2 * δ := by
  have ha := norm_square_close hv hδ hx
  have hb := norm_square_close (v := -v) (by simpa using hv) hδ (by simpa using hy)
  have hh : x + y = (x - v) + (y + v) := by abel
  constructor
  · change |-(‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 + 1| ≤ 3 * δ
    rw [show -(‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 + 1 =
      -((‖x‖ ^ 2 - 1) + (‖y‖ ^ 2 - 1)) / 2 by ring, abs_div, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), div_le_iff₀ (by norm_num)]
    linarith [(abs_add_le (‖x‖ ^ 2 - 1) (‖y‖ ^ 2 - 1)).trans (add_le_add ha hb)]
  · change ‖x + y‖ ≤ 2 * δ
    rw [hh]
    linarith [(norm_add_le (x - v) (y + v)).trans (add_le_add hx hy)]

def centerDistance (w : ℝ × E) : ℝ :=
  Real.sqrt ((w.1 + 1) ^ 2 + ‖w.2‖ ^ 2)

theorem support_bound {x y v : E} {δ : ℝ} (hv : ‖v‖ = 1)
    (hδ : δ ≤ 1) (hx : ‖x - v‖ ≤ δ) (hy : ‖y + v‖ ≤ δ) :
    centerDistance (sumLift x y) ≤ 4 * δ := by
  have hd : 0 ≤ δ := (norm_nonneg _).trans hx
  obtain ⟨ha, hb⟩ := coordinates hv hδ hx hy
  have ha' := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hb' := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [sq_abs] at ha'
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · nlinarith [sq_nonneg δ]

/-- Any convolution formed from the two lifted caps is carried by the stated ball. -/
theorem pushed_measure_support [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {v : E} {δ : ℝ} (hv : ‖v‖ = 1) (hδ : δ ≤ 1)
    (hμ : ∀ᵐ x ∂μ, ‖x - v‖ ≤ δ) (hν : ∀ᵐ y ∂ν, ‖y + v‖ ≤ δ) :
    ∀ᵐ w ∂(μ.prod ν).map (fun z : E × E => sumLift z.1 z.2),
      centerDistance w ≤ 4 * δ := by
  have hf : Continuous (fun z : E × E => sumLift z.1 z.2) := by
    unfold sumLift
    fun_prop
  have hg : Continuous (centerDistance : ℝ × E → ℝ) := by
    unfold centerDistance
    fun_prop
  apply (ae_map_iff hf.measurable.aemeasurable
    (isClosed_le hg continuous_const).measurableSet).mpr
  have hcaps : MeasurableSet {z : E × E | ‖z.1 - v‖ ≤ δ ∧ ‖z.2 + v‖ ≤ δ} :=
    ((isClosed_le (f := fun z : E × E => ‖z.1 - v‖)
      (by fun_prop) continuous_const).measurableSet).inter
      ((isClosed_le (f := fun z : E × E => ‖z.2 + v‖)
        (by fun_prop) continuous_const).measurableSet)
  have hh : ∀ᵐ z ∂μ.prod ν, ‖z.1 - v‖ ≤ δ ∧ ‖z.2 + v‖ ≤ δ :=
    (Measure.ae_prod_iff_ae_ae hcaps).mpr <|
      hμ.mono fun _ hx => hν.mono fun _ hy => ⟨hx, hy⟩
  exact hh.mono fun _ h => support_bound hv hδ h.1 h.2

variable [InnerProductSpace ℝ E]

theorem directional_separation {x y v : E} {δ : ℝ} (hv : ‖v‖ = 1)
    (hx : ‖x - v‖ ≤ δ) (hy : ‖y + v‖ ≤ δ) :
    2 - 2 * δ ≤ ⟪x - y, v⟫ := by
  have ha : |⟪x - v, v⟫| ≤ δ := by
    exact (abs_real_inner_le_norm _ _).trans (by simpa only [hv, mul_one] using hx)
  have hb : |⟪y + v, v⟫| ≤ δ := by
    exact (abs_real_inner_le_norm _ _).trans (by simpa only [hv, mul_one] using hy)
  have hself : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  rw [inner_sub_left]
  rw [inner_sub_left, hself] at ha
  rw [inner_add_left, hself] at hb
  linarith [(abs_le.mp ha).1, (abs_le.mp hb).2]

/-- Moving along opposite directions keeps the second coordinate fixed.
The derivative of the first coordinate at zero is the negative separation. -/
theorem slice_derivative (x y v : E) :
    HasDerivAt (fun t : ℝ => (sumLift (x + t • v) (y - t • v)).1)
      (-⟪x - y, v⟫) 0 := by
  let A : ℝ := -(‖x‖ ^ 2 + ‖y‖ ^ 2) / 2
  let B : ℝ := -⟪x - y, v⟫
  let C : ℝ := -(‖v‖ ^ 2)
  have hfun : (fun t : ℝ => (sumLift (x + t • v) (y - t • v)).1) =
      fun t : ℝ => A + B * t + C * t ^ 2 := by
    funext t
    simp only [sumLift, norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_sub_left, A, B, C]
    ring
  rw [hfun]
  have hd := (((hasDerivAt_const (0 : ℝ) A).add ((hasDerivAt_id (0 : ℝ)).const_mul B)).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul C))
  have hd' : HasDerivAt (fun t : ℝ => A + B * t + C * t ^ 2)
      (0 + B * 1 + C * ((2 : ℝ) * (0 : ℝ) ^ (1 : ℕ) * 1)) (0 : ℝ) := hd
  simpa [B] using hd'

end Mo137834

end

open MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace OMA.S_mo_137834

section Slicing

open Set Mo137834
open scoped ENNReal

variable {n : ℕ}

private theorem norm_e₁ (hn : 0 < n) : ‖e₁ n‖ = 1 := by
  let i : Fin n := ⟨0, hn⟩
  have he : e₁ n = EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [e₁, PiLp.single_apply, i, Fin.ext_iff]
  rw [he, PiLp.norm_single, norm_one]

/-- A map expanding distances on a subset of the line cannot decrease its volume.
Use the Lipschitz inverse on the image, so no regularity of the subset is needed. -/
private theorem expanding_volume {s b : Set ℝ} {f : ℝ → ℝ}
    (hb : MapsTo f s b) (h : ∀ t ∈ s, ∀ u ∈ s, dist t u ≤ dist (f t) (f u)) :
    volume s ≤ volume b := by
  have hi : InjOn f s := by
    intro t ht u hu he
    have := h t ht u hu
    rwa [he, dist_self, dist_le_zero] at this
  have hl : LipschitzOnWith 1 (Function.invFunOn f s) (f '' s) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩
    rw [hi.leftInvOn_invFunOn ht, hi.leftInvOn_invFunOn hu, NNReal.coe_one, one_mul]
    exact h t ht u hu
  have hle := hl.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hi.invFunOn_image (Subset.refl s), hausdorffMeasure_real, ENNReal.coe_one,
    ENNReal.one_rpow, one_mul] at hle
  exact hle.trans (measure_mono hb.image_subset)

/-- The exact quadratic increment is a one-sided strengthening of the derivative estimate. -/
private theorem slice_drop {x y v : E n} {δ u : ℝ} (hv : ‖v‖ = 1) (hd : δ ≤ 1 / 2)
    (hx : ‖x - v‖ ≤ δ) (hy : ‖y + v‖ ≤ δ) (hu : 0 ≤ u) :
    u ≤ (sumLift x y).1 - (sumLift (x + u • v) (y - u • v)).1 := by
  have hsep : 1 ≤ ⟪x - y, v⟫ := by linarith [directional_separation hv hx hy]
  calc
    u ≤ u * ⟪x - y, v⟫ + u ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hsep hu]
    _ = _ := by
      simp only [sumLift, norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_sub_left, hv]
      ring

private theorem slice_volume {v : E n} {δ : ℝ} (hv : ‖v‖ = 1) (hd : δ ≤ 1 / 2)
    (x z : E n) {s b : Set ℝ}
    (h : ∀ t ∈ s, ‖x + t • v - v‖ ≤ δ ∧ ‖z - (x + t • v) + v‖ ≤ δ ∧
      (sumLift (x + t • v) (z - (x + t • v))).1 ∈ b) :
    volume s ≤ volume b := by
  let f := fun t : ℝ => (sumLift (x + t • v) (z - (x + t • v))).1
  have hle (t : ℝ) (ht : t ∈ s) (u : ℝ) (htu : t ≤ u) : dist t u ≤ dist (f t) (f u) := by
    have hdif := slice_drop hv hd (h t ht).1 (h t ht).2.1 (sub_nonneg.mpr htu)
    rw [show x + t • v + (u - t) • v = x + u • v by rw [sub_smul]; abel,
      show z - (x + t • v) - (u - t) • v = z - (x + u • v) by rw [sub_smul]; abel] at hdif
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm t, abs_of_nonneg (sub_nonneg.mpr htu)]
    exact hdif.trans (le_abs_self _)
  apply expanding_volume (f := f) (fun t ht => (h t ht).2.2)
  intro t ht u hu
  rcases le_total t u with htu | hut
  · exact hle t ht u htu
  · rw [dist_comm, dist_comm (f t)]
    exact hle u hu t hut

/-- At fixed spatial sum `z`, average the slice estimate over translations by
`t • v` with `0 ≤ t ≤ r`. The translated base points lie in the enlarged cap. -/
private theorem fiber_volume {v : E n} {δ r : ℝ} (hv : ‖v‖ = 1) (hd : δ ≤ 1 / 2)
    (z : E n) {s : Set (E n)} (hs : MeasurableSet s) {b : Set ℝ}
    (h : ∀ x ∈ s, ‖x - v‖ ≤ δ ∧ ‖z - x + v‖ ≤ δ ∧ (sumLift x (z - x)).1 ∈ b) :
    volume s * ENNReal.ofReal r ≤ volume b * volume (Metric.closedBall v (δ + r)) := by
  classical
  let S := {p : E n × ℝ | p.2 ∈ Icc 0 r ∧ p.1 + p.2 • v ∈ s}
  have hS : MeasurableSet S := (measurable_snd measurableSet_Icc).inter
    (hs.preimage (show Continuous (fun p : E n × ℝ => p.1 + p.2 • v) by fun_prop).measurable)
  let U := Metric.closedBall v (δ + r)
  have hU : MeasurableSet U := measurableSet_closedBall
  calc
    _ = ∫⁻ t, (Icc 0 r).indicator (fun _ => volume s) t := by
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, sub_zero]
    _ = (volume.prod volume) S := by
      rw [Measure.prod_apply_symm hS]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ Icc 0 r
      · rw [indicator_of_mem ht]
        simp only [S, preimage_ofPred_eq, ht, true_and]
        exact (measure_preimage_add_right volume (t • v) s).symm
      · rw [indicator_of_notMem ht]
        simp only [S, preimage_ofPred_eq, ht, false_and, ofPred_false, measure_empty]
    _ ≤ ∫⁻ x, U.indicator (fun _ => volume b) x := by
      rw [Measure.prod_apply hS]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        exact slice_volume hv hd x z (fun t ht => h _ ht.2)
      · rw [indicator_of_notMem hx]
        suffices Prod.mk x ⁻¹' S = ∅ by rw [this, measure_empty]
        apply eq_empty_of_forall_notMem
        intro t ht
        obtain ⟨⟨ht₀, htr⟩, hxt⟩ : t ∈ Icc 0 r ∧ x + t • v ∈ s := ht
        apply hx
        rw [Metric.mem_closedBall, dist_eq_norm,
          show x - v = x + t • v - v - t • v by abel]
        apply (norm_sub_le _ _).trans
        refine add_le_add (h _ hxt).1 ?_
        rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₀, hv, mul_one]
    _ = _ := by rw [lintegral_indicator hU, setLIntegral_const]

private theorem sumLift_eq (x y : E n) : sumLift x y = lift x + lift y := by
  ext1
  · simp only [sumLift, lift, Prod.fst_add]
    ring
  · rfl

/-- Shear the spatial variables to `(x,z) = (x,x+y)` and integrate the fiber bound
in `z`. This applies to any measurable subset of the two caps mapping into `A`. -/
private theorem cap_volume {v : E n} {δ r : ℝ} (hv : ‖v‖ = 1) (hd : δ ≤ 1 / 2)
    {S : Set (E n × E n)} (hS : MeasurableSet S) {A : Set (ℝ × E n)} (hA : MeasurableSet A)
    (h : ∀ p ∈ S, ‖p.1 - v‖ ≤ δ ∧ ‖p.2 + v‖ ≤ δ ∧ lift p.1 + lift p.2 ∈ A) :
    volume S * ENNReal.ofReal r ≤ volume A * volume (Metric.closedBall v (δ + r)) := by
  let L := fun p : E n × E n => (p.1, p.2 - p.1)
  have hL : MeasurePreserving L volume volume := measurePreserving_prod_sub volume volume
  rw [← hL.measure_preimage hS.nullMeasurableSet, Measure.volume_eq_prod (E n) (E n),
    Measure.prod_apply_symm (hL.measurable hS), Measure.volume_eq_prod ℝ (E n),
    Measure.prod_apply_symm hA, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_mul_const' _ _ measure_closedBall_lt_top.ne]
  refine lintegral_mono fun z => ?_
  apply fiber_volume hv hd z ((hL.measurable hS).preimage (by fun_prop))
  intro x hx
  obtain ⟨h₁, h₂, hm⟩ := h (x, z - x) hx
  refine ⟨h₁, h₂, ?_⟩
  change ((sumLift x (z - x)).1, z) ∈ A
  rw [← sumLift_eq] at hm
  simpa only [sumLift, show x + (z - x) = z by abel] using hm

end Slicing

section Amplitude

open scoped FourierTransform

/-- A single time slice suffices for the estimate on the amplitude. -/
private theorem invert_packet_slice {n : ℕ} {f : E n → ℂ} (hf : Continuous f)
    (hs : HasCompactSupport f) (t : ℝ) {B : E n → ℝ} (hB : Integrable B)
    (hb : ∀ x, ‖wave f t x‖ ≤ B x) (ξ : E n) :
    ‖f ξ‖ ≤ ∫ x, B x := by
  let F := fun η => f η * expTwoPiI (t * (lift η).1)
  have hc : Continuous F := by
    unfold F lift expTwoPiI
    fun_prop
  have hi : Integrable F := hc.integrable_of_hasCompactSupport hs.mul_right
  have hw : 𝓕⁻ F = wave f t := by
    funext x
    rw [Real.fourierInv_eq', wave]
    apply integral_congr_ae
    filter_upwards with η
    simp only [F, expTwoPiI, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, mul_add, Complex.exp_add, real_inner_comm x η]
    ring_nf
  have hcw : Continuous (𝓕⁻ F) := by
    exact VectorFourier.fourierIntegral_continuous (L := -innerₗ (E n))
      Real.continuous_fourierChar continuous_inner.neg hi
  have hm : ∀ x, ‖𝓕⁻ F x‖ ≤ B x := hw.symm ▸ hb
  have hI : Integrable (𝓕⁻ F) :=
    hB.mono' hcw.aestronglyMeasurable (ae_of_all _ hm)
  have hF : Integrable (𝓕 F) := by
    simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using hI.comp_neg
  calc
    ‖f ξ‖ = ‖F ξ‖ := by simp [F, expTwoPiI, Complex.norm_exp]
    _ = ‖𝓕 (𝓕⁻ F) ξ‖ := by rw [hi.fourier_fourierInv_eq hF hc.continuousAt]
    _ ≤ ∫ x, ‖𝓕⁻ F x‖ :=
      VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
        (innerₗ (E n)) _ _
    _ ≤ ∫ x, B x := integral_mono hI.norm hB hm

/-- Integrating the packet majorant over space costs a factor of `R^(n/2)`.
Fourier inversion at time `R/2` therefore gives a bound uniform in the two centers. -/
theorem amplitude_bound (n : ℕ) (K : ℕ → ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (R c₀ : ℝ), 0 < R → ∀ (v x₀ : E n) (f : E n → ℂ),
      IsWavePacket R c₀ K v x₀ f → ∀ ξ, ‖f ξ‖ ≤ D * R ^ ((n : ℝ) / 4) := by
  let W := fun y : E n => ((1 + ‖y‖) ^ (n + 1))⁻¹
  have hW : Integrable W := by
    have hd : (Module.finrank ℝ (E n) : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      simp [E]
    have hh (y : E n) : 0 ≤ 1 + ‖y‖ := by positivity
    simpa only [Real.rpow_neg (hh _), Real.rpow_natCast]
      using (integrable_one_add_norm (μ := volume) hd)
  let D₀ := K (n + 1) * ∫ y, W y
  refine ⟨|D₀| + 1, by positivity, ?_⟩
  intro R c₀ hR v x₀ f hf ξ
  let r := R ^ (1 / 2 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hR _
  let a := x₀ + (R / 2) • v
  let A := K (n + 1) * R ^ (-(n : ℝ) / 4)
  have hWr : Integrable (fun y : E n => W (r⁻¹ • y)) := by
    have hm : Integrable W (Measure.map (fun y : E n => r⁻¹ • y) volume) := by
      rw [Measure.map_addHaar_smul _ (inv_ne_zero hr.ne')]
      exact hW.smul_measure ENNReal.ofReal_ne_top
    exact hm.comp_measurable (by fun_prop)
  have hs := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) hf.2.1
  have hb : ∀ x, ‖wave f (R / 2) x‖ ≤ A * W (r⁻¹ • (x - a)) := by
    intro x
    apply (hf.2.2 (n + 1) (R / 2) ⟨le_rfl, by linarith⟩ x).trans_eq
    change A / (1 + ‖x - a‖ / r) ^ (n + 1) = _
    rw [show W (r⁻¹ • (x - a)) = ((1 + ‖x - a‖ / r) ^ (n + 1))⁻¹ by
      simp [W, norm_smul, abs_of_pos hr, div_eq_inv_mul], div_eq_mul_inv]
  calc
    ‖f ξ‖ ≤ ∫ x, A * W (r⁻¹ • (x - a)) :=
      invert_packet_slice hf.1.continuous hs _ ((hWr.comp_sub_right a).const_mul A) hb ξ
    _ = A * (r ^ n * ∫ y, W y) := by
      rw [integral_const_mul, integral_sub_right_eq_self (fun y => W (r⁻¹ • y)),
        Measure.integral_comp_inv_smul_of_nonneg volume W hr.le,
        finrank_euclideanSpace_fin, smul_eq_mul]
    _ = D₀ * R ^ ((n : ℝ) / 4) := by
      have he : R ^ (-(n : ℝ) / 4) * r ^ n = R ^ ((n : ℝ) / 4) := by
        unfold r
        rw [← Real.rpow_mul_natCast hR.le, ← Real.rpow_add hR]
        congr 1
        ring
      unfold D₀ A
      rw [← he]
      ring
    _ ≤ (|D₀| + 1) * R ^ ((n : ℝ) / 4) := by
      exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self D₀]) (by positivity)

end Amplitude

section Density

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SigmaFinite ν] {T : X → Y} {F : X → ℂ} {B : ℝ}

/-- A positive part has a density in the closed interval `[0, B]`. Truncating its
Radon–Nikodym derivative changes it only on a null set. -/
private theorem positive_density (hT : Measurable T) (hB : 0 < B)
    (h : (μ.withDensity (fun p => ENNReal.ofReal ‖F p‖)).map T ≤ ENNReal.ofReal B • ν)
    {f : X → ℝ} (hf : Integrable f μ) (hle : ∀ p, f p ≤ ‖F p‖) :
    ∃ g : Y → ℝ, Integrable g ν ∧
      (∀ A : Set Y, MeasurableSet A →
        (∫⁻ p in T ⁻¹' A, ENNReal.ofReal (f p) ∂μ).toReal = ∫ w in A, g w ∂ν) ∧
      ∀ w, 0 ≤ g w ∧ g w ≤ B := by
  let ρ := (μ.withDensity (fun p => ENNReal.ofReal (f p))).map T
  have : IsFiniteMeasure ρ := by
    have := isFiniteMeasure_withDensity_ofReal hf.hasFiniteIntegral
    exact Measure.isFiniteMeasure_map _ _
  have hρ : ρ ≤ ENNReal.ofReal B • ν := by
    refine le_trans (Measure.map_mono (withDensity_mono ?_) hT) h
    exact ae_of_all _ fun p => ENNReal.ofReal_le_ofReal (hle p)
  have hle' : ρ.rnDeriv ν ≤ᵐ[ν] (fun _ => ENNReal.ofReal B) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (ρ.measurable_rnDeriv ν)
      fun s _ _ => (Measure.setLIntegral_rnDeriv_le s).trans ?_
    rw [setLIntegral_const]
    exact hρ s
  let g := fun w => min (ρ.rnDeriv ν w).toReal B
  have heq : (fun w => (ρ.rnDeriv ν w).toReal) =ᵐ[ν] g := by
    filter_upwards [hle'] with w hw
    exact (min_eq_left ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hw).trans_eq
      (ENNReal.toReal_ofReal hB.le))).symm
  refine ⟨g, Measure.integrable_toReal_rnDeriv.congr heq, ?_,
    fun w => ⟨le_min ENNReal.toReal_nonneg hB.le, min_le_right _ _⟩⟩
  intro A hA
  rw [← integral_congr_ae (ae_restrict_of_ae heq),
    Measure.setIntegral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le_smul hρ),
    measureReal_def]
  unfold ρ
  rw [Measure.map_apply hT hA, withDensity_apply _ (hT hA)]

private theorem real_density (hT : Measurable T) (hB : 0 < B)
    (h : (μ.withDensity (fun p => ENNReal.ofReal ‖F p‖)).map T ≤ ENNReal.ofReal B • ν)
    {f : X → ℝ} (hf : Integrable f μ) (hle : ∀ p, |f p| ≤ ‖F p‖) :
    ∃ g : Y → ℝ, Integrable g ν ∧
      (∀ A : Set Y, MeasurableSet A →
        ∫ p in T ⁻¹' A, f p ∂μ = ∫ w in A, g w ∂ν) ∧
      ∀ w, |g w| ≤ B := by
  obtain ⟨u, hu, huA, huB⟩ := positive_density hT hB h hf
    (fun p => (le_abs_self _).trans (hle p))
  obtain ⟨v, hv, hvA, hvB⟩ := positive_density hT hB h hf.neg
    (fun p => (neg_le_abs _).trans (hle p))
  refine ⟨fun w => u w - v w, hu.sub hv, ?_, ?_⟩
  · intro A hA
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf.integrableOn,
      integral_sub hu.integrableOn hv.integrableOn, ← huA A hA, ← hvA A hA]
    rfl
  · intro w
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hvB w).1).trans (huB w).2,
      (sub_le_self _ (huB w).1).trans (hvB w).2⟩

/-- Reassemble the four positive parts into a single complex density with an
everywhere bound. -/
theorem bounded_density (hT : Measurable T) (hF : Integrable F μ) (hB : 0 < B)
    (h : (μ.withDensity (fun p => ENNReal.ofReal ‖F p‖)).map T ≤ ENNReal.ofReal B • ν) :
    ∃ g : Y → ℂ, Integrable g ν ∧
      (∀ A : Set Y, MeasurableSet A →
        ∫ p in T ⁻¹' A, F p ∂μ = ∫ w in A, g w ∂ν) ∧
      ∀ w, ‖g w‖ ≤ 2 * B := by
  obtain ⟨u, hu, huA, huB⟩ := real_density hT hB h hF.re
    (fun p => Complex.abs_re_le_norm (F p))
  obtain ⟨v, hv, hvA, hvB⟩ := real_density hT hB h hF.im
    (fun p => Complex.abs_im_le_norm (F p))
  have hu' : Integrable (fun w => (u w : ℂ)) ν := hu.ofReal
  have hv' : Integrable (fun w => (v w : ℂ) * Complex.I) ν := hv.ofReal.mul_const _
  refine ⟨fun w => (u w : ℂ) + (v w : ℂ) * Complex.I, hu'.add hv', ?_, ?_⟩
  · intro A hA
    rw [integral_add hu'.integrableOn hv'.integrableOn, integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal, ← huA A hA, ← hvA A hA,
      integral_re hF.integrableOn, integral_im hF.integrableOn,
      RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Complex.re_add_im]
  · intro w
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_add, add_zero]
    rw [two_mul]
    exact add_le_add (huB w) (hvB w)

end Density

section FourierIdentity

open Filter
open scoped Topology

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {T : X → Y} {F : X → ℂ} {G : Y → ℂ}

private theorem integral_mul_simple_comp (hT : Measurable T) (hF : Integrable F μ)
    (s : SimpleFunc Y ℂ) :
    ∫ x, F x * s (T x) ∂μ =
      ∑ c ∈ s.range, (∫ x in T ⁻¹' (s ⁻¹' {c}), F x ∂μ) * c := by
  classical
  have hm (c : ℂ) := hT (s.measurableSet_fiber c)
  calc
    _ = ∫ x, ∑ c ∈ s.range, (T ⁻¹' (s ⁻¹' {c})).indicator (fun u => F u * c) x ∂μ := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      dsimp only
      rw [Finset.sum_eq_single_of_mem _ (s.mem_range_self (T x))]
      · simp
      · intro c _ hc
        exact Set.indicator_of_notMem (show x ∉ T ⁻¹' (s ⁻¹' {c}) from Ne.symm hc) _
    _ = _ := by
      rw [integral_finsetSum _ fun c _ => (hF.mul_const c).indicator (hm c)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_indicator (hm c), integral_mul_const]

private theorem tendsto_integral_mul_test (hT : Measurable T) (hF : Integrable F μ)
    {ψ : Y → ℂ} (hm : Measurable ψ) (hu : ∀ y, ‖ψ y‖ = 1) :
    Tendsto (fun n => ∫ x, F x * SimpleFunc.approxOn ψ hm Set.univ 0 (Set.mem_univ _) n
      (T x) ∂μ) atTop (𝓝 (∫ x, F x * ψ (T x) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖ * 2) ?_
    (hF.norm.mul_const _) ?_ ?_
  · intro n
    exact hF.aestronglyMeasurable.mul
      (((SimpleFunc.approxOn ψ hm Set.univ 0 (Set.mem_univ _) n).measurable.comp hT).aestronglyMeasurable)
  · intro n
    refine ae_of_all _ fun x => ?_
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa [hu, one_add_one_eq_two] using
      SimpleFunc.norm_approxOn_zero_le hm (Set.mem_univ 0) (T x) n
  · refine ae_of_all _ fun x => tendsto_const_nhds.mul ?_
    exact SimpleFunc.tendsto_approxOn hm (Set.mem_univ _) (by simp)

/-- Equality on measurable sets extends to bounded oscillatory tests by approximation. -/
private theorem pushforward_unit_test (hT : Measurable T) (hF : Integrable F μ)
    (hG : Integrable G ν) (he : ∀ A : Set Y, MeasurableSet A →
      ∫ x in T ⁻¹' A, F x ∂μ = ∫ y in A, G y ∂ν)
    {ψ : Y → ℂ} (hm : Measurable ψ) (hu : ∀ y, ‖ψ y‖ = 1) :
    ∫ y, G y * ψ y ∂ν = ∫ x, F x * ψ (T x) ∂μ := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_integral_mul_test measurable_id hG hm hu)
    (tendsto_integral_mul_test hT hF hm hu) ?_
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [integral_mul_simple_comp measurable_id hG, integral_mul_simple_comp hT hF]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [he _ (SimpleFunc.measurableSet_fiber _ _)]
  rfl

private theorem expTwoPiI_add (a b : ℝ) :
    expTwoPiI (a + b) = expTwoPiI a * expTwoPiI b := by
  simp only [expTwoPiI, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- The convolution density has Fourier transform equal to the product of the waves. -/
theorem fourier_eq {n : ℕ} {f₁ f₂ : E n → ℂ} {g : ℝ × E n → ℂ}
    (h₁ : Integrable f₁) (h₂ : Integrable f₂) (hg : Integrable g)
    (he : ∀ A : Set (ℝ × E n), MeasurableSet A →
      ∫ p in {p : E n × E n | lift p.1 + lift p.2 ∈ A}, f₁ p.1 * f₂ p.2 = ∫ w in A, g w)
    (t : ℝ) (x : E n) : stFourier g t x = wave f₁ t x * wave f₂ t x := by
  let T : E n × E n → ℝ × E n := fun p => lift p.1 + lift p.2
  let ψ : ℝ × E n → ℂ := fun w => expTwoPiI (t * w.1 + ⟪x, w.2⟫)
  have hT : Continuous T := by unfold T lift; fun_prop
  have hm : Continuous ψ := by unfold ψ expTwoPiI; fun_prop
  have hu (w : ℝ × E n) : ‖ψ w‖ = 1 := by simp [ψ, expTwoPiI, Complex.norm_exp]
  refine (pushforward_unit_test hT.measurable (h₁.mul_prod h₂) hg he hm.measurable hu).trans ?_
  unfold wave
  rw [← integral_prod_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  have hψ : ψ (T p) = ψ (lift p.1) * ψ (lift p.2) := by
    unfold ψ T
    rw [← expTwoPiI_add, Prod.fst_add, Prod.snd_add, inner_add_right, mul_add]
    congr 1
    ring
  dsimp only
  rw [hψ]
  exact mul_mul_mul_comm _ _ _ _

end FourierIdentity

section PacketEstimate

open scoped ENNReal
open Mo137834

variable {n : ℕ}

/-- Weight the geometric estimate by a uniform amplitude bound. Keeping the scale
on both sides until the final cancellation also covers sets of infinite measure. -/
private theorem weighted_cap_bound {v : E n} {δ r M B : ℝ} (hv : ‖v‖ = 1)
    (hd : δ ≤ 1 / 2) (hr : 0 < r) {F : E n × E n → ℂ} (hf : Continuous F)
    (hcap : ∀ p ∈ Function.support F, ‖p.1 - v‖ ≤ δ ∧ ‖p.2 + v‖ ≤ δ)
    (hM : ∀ p, ‖F p‖ ≤ M)
    (hB : ENNReal.ofReal M * volume (Metric.closedBall v (δ + r)) =
      ENNReal.ofReal B * ENNReal.ofReal r) :
    (volume.withDensity (fun p => ENNReal.ofReal ‖F p‖)).map
        (fun p => lift p.1 + lift p.2) ≤ ENNReal.ofReal B • volume := by
  let T := fun p : E n × E n => lift p.1 + lift p.2
  have hT : Continuous T := by unfold T lift; fun_prop
  rw [Measure.le_iff]
  intro A hA
  have hS := hf.isOpen_support.measurableSet
  have hq := hT.measurable hA
  have hc := cap_volume (r := r) hv hd (hS.inter hq) hA
    (fun p hp => ⟨(hcap p hp.1).1, (hcap p hp.1).2, hp.2⟩)
  rw [Measure.map_apply hT.measurable hA, withDensity_apply _ hq, Measure.smul_apply,
    smul_eq_mul]
  calc
    _ ≤ ∫⁻ p in T ⁻¹' A, (Function.support F).indicator (fun _ => ENNReal.ofReal M) p := by
      refine lintegral_mono fun p => ?_
      by_cases hp : p ∈ Function.support F
      · rw [Set.indicator_of_mem hp]
        exact ENNReal.ofReal_le_ofReal (hM p)
      · simp [Function.notMem_support.mp hp]
    _ = ENNReal.ofReal M * volume (Function.support F ∩ T ⁻¹' A) := by
      rw [setLIntegral_indicator hS, setLIntegral_const]
    _ ≤ _ := by
      apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hr).ne'
        ENNReal.ofReal_ne_top).mp
      rw [mul_assoc]
      refine (mul_le_mul_right hc _).trans_eq ?_
      rw [mul_left_comm, hB]
      ac_rfl

private noncomputable def capConstant (n : ℕ) (c₀ D : ℝ) : ℝ :=
  D ^ 2 * (c₀ + 1) ^ n * volume.real (Metric.ball (0 : E n) 1)

private theorem capConstant_pos {c₀ D : ℝ} (hc : 0 < c₀) (hD : 0 < D) :
    0 < capConstant n c₀ D := by
  unfold capConstant
  exact mul_pos (by positivity)
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne)

/-- The two factors of `R^(n/4)` cancel the entire volume scaling of the enlarged
cap. The length of the averaging interval accounts for the remaining `R^(1/2)`. -/
private theorem cap_scaling (v : E n) {c₀ D R : ℝ} (hc : 0 < c₀) (hD : 0 < D)
    (hR : 0 < R) :
    ENNReal.ofReal ((D * R ^ ((n : ℝ) / 4)) ^ 2) *
        volume (Metric.closedBall v (c₀ * R ^ (-(1 / 2 : ℝ)) + R ^ (-(1 / 2 : ℝ)))) =
      ENNReal.ofReal (capConstant n c₀ D * R ^ (1 / 2 : ℝ)) *
        ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) := by
  have hcD := capConstant_pos (n := n) hc hD
  have hvol : volume (Metric.ball (0 : E n) 1) =
      ENNReal.ofReal (volume.real (Metric.ball (0 : E n) 1)) :=
    (ofReal_measureReal measure_ball_lt_top.ne).symm
  rw [Measure.addHaar_closedBall volume v (by positivity), finrank_euclideanSpace_fin,
    hvol, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hcan : (R ^ ((n : ℝ) / 4)) ^ 2 * (R ^ (-(1 / 2 : ℝ))) ^ n = 1 := by
    rw [← Real.rpow_mul_natCast hR.le, ← Real.rpow_mul_natCast hR.le,
      ← Real.rpow_add hR, show (n : ℝ) / 4 * ↑(2 : ℕ) + -(1 / 2) * n = 0 by push_cast; ring,
      Real.rpow_zero]
  have hr : R ^ (1 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero]
  rw [show c₀ * R ^ (-(1 / 2 : ℝ)) + R ^ (-(1 / 2 : ℝ)) =
    (c₀ + 1) * R ^ (-(1 / 2 : ℝ)) by ring, mul_pow, mul_pow, mul_assoc (capConstant n c₀ D),
    hr, mul_one]
  calc
    _ = capConstant n c₀ D * ((R ^ ((n : ℝ) / 4)) ^ 2 * (R ^ (-(1 / 2 : ℝ))) ^ n) := by
      unfold capConstant
      ring
    _ = _ := by rw [hcan, mul_one]

/-- The support estimate has slack, so we can choose the representative to vanish
everywhere outside the requested *open* ball. -/
private theorem in_stBall {x y v : E n} {c₀ r : ℝ} (hv : ‖v‖ = 1)
    (hc : 0 < c₀) (hr : 0 < r) (hd : c₀ * r ≤ 1 / 2)
    (hx : ‖x - v‖ ≤ c₀ * r) (hy : ‖y + v‖ ≤ c₀ * r) :
    lift x + lift y ∈ stBall (lift v + lift (-v)) (5 * c₀ * r) := by
  have hb := support_bound hv (show c₀ * r ≤ 1 by linarith) hx hy
  have hcenter : lift v + lift (-v) = (-1, 0) := by
    rw [← sumLift_eq]
    norm_num [sumLift, hv]
  rw [hcenter, ← sumLift_eq]
  simpa only [stBall, Set.mem_ofPred_eq, sub_neg_eq_add, sub_zero, centerDistance] using
    (hb.trans_lt (show 4 * (c₀ * r) < 5 * c₀ * r by nlinarith [mul_pos hc hr]))

private theorem packet_integrable {R c₀ : ℝ} {K : ℕ → ℝ} {v x₀ : E n} {f : E n → ℂ}
    (hf : IsWavePacket R c₀ K v x₀ f) : Integrable f :=
  hf.1.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hf.2.1)

/-- The bound without the factor `R^ε` holds for any pair of antipodal unit velocities. -/
theorem opposite_packets {v : E n} (hv : ‖v‖ = 1) {c₀ : ℝ} (hc : 0 < c₀) (K : ℕ → ℝ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ R : ℝ, max 1 ((2 * c₀) ^ 2) ≤ R → ∀ (x₁ x₂ : E n) (f₁ f₂ : E n → ℂ),
      IsWavePacket R c₀ K v x₁ f₁ → IsWavePacket R c₀ K (-v) x₂ f₂ →
      ∃ g : ℝ × E n → ℂ, Integrable g ∧
        (∀ A : Set (ℝ × E n), MeasurableSet A →
          ∫ p in {p : E n × E n | lift p.1 + lift p.2 ∈ A}, f₁ p.1 * f₂ p.2 = ∫ w in A, g w) ∧
        (∀ (t : ℝ) (x : E n), stFourier g t x = wave f₁ t x * wave f₂ t x) ∧
        Function.support g ⊆ stBall (lift v + lift (-v)) (5 * c₀ * R ^ (-(1 / 2 : ℝ))) ∧
        ∀ w, ‖g w‖ ≤ C₁ * R ^ (1 / 2 : ℝ) := by
  classical
  obtain ⟨D, hD, hamp⟩ := amplitude_bound n K
  have hcD := capConstant_pos (n := n) hc hD
  refine ⟨2 * capConstant n c₀ D, by positivity, ?_⟩
  intro R hR x₁ x₂ f₁ f₂ h₁ h₂
  have hR₀ : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
  let r := R ^ (-(1 / 2 : ℝ))
  have hr : 0 < r := by unfold r; positivity
  have hd : c₀ * r ≤ 1 / 2 := by
    have hs := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hR)
    unfold r
    rw [Real.rpow_neg hR₀.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      div_le_iff₀ (Real.sqrt_pos.mpr hR₀)]
    linarith
  let T := fun p : E n × E n => lift p.1 + lift p.2
  let F := fun p : E n × E n => f₁ p.1 * f₂ p.2
  have hT : Continuous T := by unfold T lift; fun_prop
  have hf : Continuous F := (h₁.1.continuous.comp continuous_fst).mul
    (h₂.1.continuous.comp continuous_snd)
  have hcap (p : E n × E n) (hp : p ∈ Function.support F) :
      ‖p.1 - v‖ ≤ c₀ * r ∧ ‖p.2 + v‖ ≤ c₀ * r := by
    have hn : f₁ p.1 * f₂ p.2 ≠ 0 := hp
    have ha := h₁.2.1 (show p.1 ∈ Function.support f₁ from left_ne_zero_of_mul hn)
    have hb := h₂.2.1 (show p.2 ∈ Function.support f₂ from right_ne_zero_of_mul hn)
    rw [Metric.mem_closedBall, dist_eq_norm] at ha hb
    rw [sub_neg_eq_add] at hb
    exact ⟨ha, hb⟩
  have hM (p : E n × E n) : ‖F p‖ ≤ (D * R ^ ((n : ℝ) / 4)) ^ 2 := by
    unfold F
    rw [norm_mul, sq]
    exact mul_le_mul (hamp R c₀ hR₀ _ _ _ h₁ p.1) (hamp R c₀ hR₀ _ _ _ h₂ p.2)
      (norm_nonneg _) (by positivity)
  have hdom := weighted_cap_bound hv hd hr hf hcap hM (cap_scaling v hc hD hR₀)
  have hi₁ := packet_integrable h₁
  have hi₂ := packet_integrable h₂
  have hi : Integrable F := hi₁.mul_prod hi₂
  obtain ⟨g, hg, he, hgB⟩ := bounded_density hT.measurable hi (by positivity) hdom
  let U := stBall (lift v + lift (-v)) (5 * c₀ * r)
  have hU : MeasurableSet U := by
    unfold U stBall
    exact (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hu := hg.indicator hU
  have he' (A : Set (ℝ × E n)) (hA : MeasurableSet A) :
      ∫ p in T ⁻¹' A, F p = ∫ w in A, U.indicator g w := by
    rw [setIntegral_indicator hU, ← he _ (hA.inter hU), Set.preimage_inter]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hT.measurable hA)
      Set.inter_subset_left
    intro p hp
    by_contra hn
    exact hp.2 ⟨hp.1, in_stBall hv hc hr hd (hcap p hn).1 (hcap p hn).2⟩
  refine ⟨U.indicator g, hu, he', fourier_eq hi₁ hi₂ hu he', Set.support_indicator_subset, ?_⟩
  intro w
  by_cases hw : w ∈ U
  · rw [Set.indicator_of_mem hw, mul_assoc]
    exact hgB w
  · rw [Set.indicator_of_notMem hw, norm_zero]
    positivity

end PacketEstimate

end OMA.S_mo_137834
open OMA.S_mo_137834

theorem OMA.solution : type_of% @OMA.S_mo_137834.main := by
  intro n hn c₀ hc
  refine ⟨5 * c₀, by positivity, max 1 ((2 * c₀) ^ 2), le_max_left _ _, ?_⟩
  intro K ε hε
  obtain ⟨C₁, hC, h⟩ := opposite_packets (norm_e₁ hn) hc K
  refine ⟨C₁, hC, ?_⟩
  intro R hR x₁ x₂ f₁ f₂ h₁ h₂
  obtain ⟨g, hg, he, hfourier, hs, hb⟩ := h R hR x₁ x₂ f₁ f₂ h₁ h₂
  refine ⟨g, hg, he, hfourier, hs, fun w => (hb w).trans ?_⟩
  have hR₁ : 1 ≤ R := (le_max_left _ _).trans hR
  have hR₀ := zero_lt_one.trans_le hR₁
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le
    (Real.one_le_rpow hR₁ hε.le)) (by positivity)

