import C0.FiniteContourIdentity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# A removable-quotient lemma for the resonant parameter

If numerator and denominator both vanish at a point and the denominator has
nonzero derivative there, the quotient has the expected limit. This is the
calculus step needed to interpret the closed formula at a resonance.
-/

noncomputable section

open Filter
open scoped Topology

namespace DirichletHeat.C0.ResonantContinuation

open DirichletHeat.C0.FiniteFourier
open DirichletHeat.C0.Prop48Remark42
open DirichletHeat.C0.CotangentResidue
open DirichletHeat.C0.GaussianFourierSum
open DirichletHeat.C0.ContourShiftAlgebra
open DirichletHeat.C0.FiniteContourIdentity

/-- The quotient of two differentiable functions has a limit at a common
zero whenever the denominator has nonzero derivative. This is the removable
singularity step, proved directly from the derivative definition. -/
theorem tendsto_div_at_common_zero {f g : ℂ → ℂ} {a f' g' : ℂ}
    (hf : HasDerivAt f f' a) (hg : HasDerivAt g g' a)
    (hfa : f a = 0) (hga : g a = 0) (hg' : g' ≠ 0) :
    Tendsto (fun z : ℂ => f z / g z) (𝓝[≠] a) (𝓝 (f' / g')) := by
  have hsub0 : Tendsto (fun z : ℂ => z - a) (𝓝 a) (𝓝 0) := by
    have hcont : ContinuousAt (fun z : ℂ => z - a) a := by fun_prop
    simpa using hcont.tendsto
  have hsubne : ∀ᶠ z in 𝓝[≠] a, z - a ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact sub_ne_zero.mpr hz
  have hsub : Tendsto (fun z : ℂ => z - a) (𝓝[≠] a) (𝓝[≠] 0) :=
    (tendsto_nhdsWithin_iff).2 ⟨hsub0.mono_left nhdsWithin_le_nhds, hsubne⟩
  have hfslope : Tendsto
      (fun z : ℂ => (z - a)⁻¹ * (f z - f a)) (𝓝[≠] a) (𝓝 f') := by
    have h := hf.tendsto_slope_zero
    have hc := h.comp hsub
    change Tendsto (fun z : ℂ => (z - a)⁻¹ • (f (a + (z - a)) - f a))
      (𝓝[≠] a) (𝓝 f') at hc
    simpa [smul_eq_mul, add_sub_cancel_right, mul_comm] using hc
  have hgslope : Tendsto
      (fun z : ℂ => (z - a)⁻¹ * (g z - g a)) (𝓝[≠] a) (𝓝 g') := by
    have h := hg.tendsto_slope_zero
    have hc := h.comp hsub
    change Tendsto (fun z : ℂ => (z - a)⁻¹ • (g (a + (z - a)) - g a))
      (𝓝[≠] a) (𝓝 g') at hc
    simpa [smul_eq_mul, add_sub_cancel_right, mul_comm] using hc
  have hgslope_ne : ∀ᶠ z in 𝓝[≠] a,
      (z - a)⁻¹ * (g z - g a) ≠ 0 :=
    hgslope.eventually (isOpen_ne.mem_nhds hg')
  have hquot : Tendsto
      (fun z : ℂ =>
        ((z - a)⁻¹ * (f z - f a)) /
          ((z - a)⁻¹ * (g z - g a)))
      (𝓝[≠] a) (𝓝 (f' / g')) := hfslope.div hgslope hg'
  apply hquot.congr'
  filter_upwards [self_mem_nhdsWithin, hgslope_ne] with z hzne hslopene
  have hz : z - a ≠ 0 := sub_ne_zero.mpr hzne
  have hgz : g z ≠ 0 := by
    intro hzero
    apply hslopene
    rw [hzero, hga]
    simp
  rw [hfa, hga]
  field_simp [hz, hgz]
  ring

variable {m M : ℕ} {χ : DirichletCharacter ℂ m}

/-- The incomplete residue sum, extended from a real saddle parameter to a
complex parameter. -/
def residueSumExt (m M : ℕ) (χ : DirichletCharacter ℂ m) (δ : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc (M + 1) (M + m),
    χ (n : ZMod m) * Complex.exp ((Real.pi : ℂ) * Complex.I *
      (2 * δ ^ 2 - 4 * δ * (n : ℂ) + (n : ℂ) ^ 2) / (m : ℂ))

/-- The finite Gaussian sum `T_m`, with its parameter extended to ℂ. -/
def gaussianFourierTExt (m : ℕ) (χ : ℕ → ℂ) (δ : ℂ) : ℂ :=
  ∑ r ∈ Finset.range (4 * m + 1),
    beta (4 * m) r * gaussSum m χ r *
      Complex.exp ((Real.pi : ℂ) * Complex.I * (r : ℂ) * δ / (m : ℂ) -
        (Real.pi : ℂ) * Complex.I * (r : ℂ) ^ 2 / (8 * (m : ℂ)))

/-- The coefficient `K_m`, extended holomorphically in its saddle parameter. -/
def gaussianFourierKExt (m : ℕ) (χ : ℕ → ℂ) (δ : ℂ) : ℂ :=
  lineDirection / (2 * (Real.sqrt (2 * (m : ℝ)) : ℂ)) *
    gaussianFourierTExt m χ δ

/-- The explicit numerator of Proposition 4.8, extended to a complex saddle
parameter on a fixed residue branch. -/
def closedNumeratorExt (m M : ℕ) (χ : DirichletCharacter ℂ m)
    (δ : ℂ) : ℂ :=
  residueSumExt m M χ δ - contourBranchPhase m δ *
    gaussianFourierKExt m (fun n => χ (n : ZMod m)) δ

/-- The denominator of the closed formula, extended to a complex parameter. -/
def closedDenominatorExt (m : ℕ) (δ : ℂ) : ℂ :=
  1 - contourBranchPhase m δ

/-- At real parameters these complex extensions agree with the finite sums
used in Proposition 4.8. -/
theorem closedNumeratorExt_at_real (m M : ℕ) (χ : DirichletCharacter ℂ m)
    (δ : ℝ) :
    closedNumeratorExt m M χ (δ : ℂ) =
      incompleteResidueSum m M χ δ - contourBranchPhase m (δ : ℂ) *
        gaussianFourierK m (fun n => χ (n : ZMod m)) δ := by
  simp [closedNumeratorExt, residueSumExt, incompleteResidueSum,
    incompleteResidueSummand, gaussianFourierKExt, gaussianFourierTExt,
    gaussianFourierK, gaussianFourierT]

/-- The numerator in the closed formula is analytic in the saddle parameter.
No regularity assumption is supplied by the user. -/
theorem closedNumeratorExt_analyticAt (m M : ℕ) (χ : DirichletCharacter ℂ m)
    (δ : ℂ) : AnalyticAt ℂ (closedNumeratorExt m M χ) δ := by
  unfold closedNumeratorExt residueSumExt gaussianFourierKExt
    gaussianFourierTExt contourBranchPhase
  fun_prop

/-- The phase derivative, written in a form that exposes its nonvanishing at
resonance. -/
theorem contourBranchPhase_hasDerivAt (m : ℕ) (δ : ℂ) :
    HasDerivAt (contourBranchPhase m)
      (((-1 : ℂ) ^ m) * Complex.exp
        (-4 * (Real.pi : ℂ) * Complex.I * δ) *
        (-4 * (Real.pi : ℂ) * Complex.I)) δ := by
  let c : ℂ := -4 * (Real.pi : ℂ) * Complex.I
  have hlin : HasDerivAt (fun z : ℂ => c * z) c δ := by
    simpa [mul_comm] using (hasDerivAt_id δ).const_mul c
  have hexp := (Complex.hasDerivAt_exp (c * δ)).comp δ hlin
  have hphase := hexp.const_mul ((-1 : ℂ) ^ m)
  change HasDerivAt (fun z : ℂ => (-1 : ℂ) ^ m * Complex.exp (c * z))
    (((-1 : ℂ) ^ m) * Complex.exp (c * δ) * c) δ
  simpa [c, mul_assoc] using hphase

/-- The phase is locally injective on the real axis at its resonant values:
two real parameters less than half a unit apart cannot give the same phase. -/
theorem contourBranchPhase_eq_of_real_close
    (m : ℕ) (x y : ℝ)
    (hphase : contourBranchPhase m (x : ℂ) = contourBranchPhase m (y : ℂ))
    (hclose : |x - y| < 1 / 2) : x = y := by
  have hpow : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have hexp : Complex.exp
      (-4 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = Complex.exp
        (-4 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) := by
    exact mul_left_cancel₀ hpow (by simpa [contourBranchPhase] using hphase)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hrel : x - y = -(n : ℝ) / 2 := by
    have him := congrArg Complex.im hn
    simp [Complex.mul_im, Complex.add_im] at him
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi] at him
    linarith
  have hn_abs : |(n : ℝ)| < 1 := by
    rw [show (n : ℝ) = -2 * (x - y) by rw [hrel]; ring]
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [abs_nonneg (x - y), hclose]
  have hnlt : -1 < (n : ℝ) ∧ (n : ℝ) < 1 := abs_lt.mp hn_abs
  have hnltZ : -1 < n ∧ n < 1 := by exact_mod_cast hnlt
  have hnzero : n = 0 := by omega
  rw [hnzero] at hrel
  linarith

/-- The closed-form quotient has a removable singularity at every resonance
inside a fixed branch. Its limit is the quotient of derivatives. In
particular, no analytic-continuation or differentiability statement is taken
as a hypothesis. -/
theorem closedFormula_tendsto_at_resonance
    (m M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (δ₀ : ℝ) (hδ₀ : (M : ℝ) < δ₀) (hδ₁ : δ₀ < (M : ℝ) + 1)
    (hρ : contourBranchPhase m (δ₀ : ℂ) = 1) :
    Tendsto
      (fun z : ℂ => closedNumeratorExt m M χ z / closedDenominatorExt m z)
      (𝓝[≠] (δ₀ : ℂ))
      (𝓝 (deriv (closedNumeratorExt m M χ) (δ₀ : ℂ) /
        (4 * (Real.pi : ℂ) * Complex.I))) := by
  let a : ℂ := (δ₀ : ℂ)
  let f : ℂ → ℂ := closedNumeratorExt m M χ
  let g : ℂ → ℂ := fun z => 1 - contourBranchPhase m z
  have hfa : f a = 0 := by
    dsimp [f, a]
    rw [closedNumeratorExt_at_real]
    exact proposition48_resonant_numerator_eq_zero m M hm χ δ₀ hδ₀ hδ₁ hρ
  have hga : g a = 0 := by
    simp [g, a, hρ]
  have hf : HasDerivAt f (deriv f a) a := by
    exact (closedNumeratorExt_analyticAt m M χ a).differentiableAt.hasDerivAt
  have hphaseD := contourBranchPhase_hasDerivAt m a
  have hg : HasDerivAt g (4 * (Real.pi : ℂ) * Complex.I) a := by
    have hphaseval : (-1 : ℂ) ^ m * Complex.exp
        (-4 * (Real.pi : ℂ) * Complex.I * a) = 1 := by
      simpa [a, contourBranchPhase] using hρ
    have hphaseD' : HasDerivAt (contourBranchPhase m)
        (-4 * (Real.pi : ℂ) * Complex.I) a := by
      simpa only [hphaseval, one_mul] using hphaseD
    have h := (hasDerivAt_const a (1 : ℂ)).sub hphaseD'
    have hfun : (fun z : ℂ => (1 : ℂ)) - contourBranchPhase m =
        fun z => 1 - contourBranchPhase m z := by
      funext z
      simp
    rw [hfun] at h
    simpa [g] using h
  have hden : (4 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hlim := tendsto_div_at_common_zero hf hg hfa hga hden
  simpa [f, g, a, closedDenominatorExt] using hlim

end DirichletHeat.C0.ResonantContinuation
