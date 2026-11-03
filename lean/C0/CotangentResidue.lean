import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Tactic
import C0.FiniteFourier
import C0.CotangentKernelShift

/-!
# The local residue of a cotangent pole

The residue computation used by the contour shift is reduced to the limit
of `(z-c) * cot (α * (z-c))` at `c`.  This module proves that limit from
the derivative of sine at zero; the value is not postulated.
-/

set_option autoImplicit false

noncomputable section

namespace DirichletHeat.C0.CotangentResidue

open Filter
open scoped Topology
open DirichletHeat.C0.FiniteFourier
open DirichletHeat.C0.Prop48Remark42
open DirichletHeat.C0.CotangentKernelShift

/-- The simple-pole factor of cotangent has residue `1/α`. -/
theorem tendsto_sub_mul_cot_of_ne_zero {α c : ℂ} (hα : α ≠ 0) :
    Tendsto (fun z : ℂ => (z - c) * Complex.cot (α * (z - c)))
      (𝓝[≠] c) (𝓝 α⁻¹) := by
  let w : ℂ → ℂ := fun z => α * (z - c)
  have hwcont : Continuous w := by
    dsimp [w]
    fun_prop
  have hw0 : Tendsto w (𝓝[≠] c) (𝓝 0) := by
    have hc : w c = 0 := by simp [w]
    have h : Tendsto w (𝓝 c) (𝓝 0) := by
      simpa [hc] using (hwcont.continuousAt (x := c)).tendsto
    exact h.mono_left nhdsWithin_le_nhds
  have hwne : ∀ᶠ z in 𝓝[≠] c, w z ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    dsimp [w]
    exact mul_ne_zero hα (sub_ne_zero.mpr hz)
  have hws : Tendsto w (𝓝[≠] c) (𝓝[≠] 0) :=
    (tendsto_nhdsWithin_iff).2 ⟨hw0, hwne⟩
  have hsinSlope : Tendsto (fun u : ℂ => u⁻¹ * Complex.sin u)
      (𝓝[≠] 0) (𝓝 1) := by
    have h := (Complex.hasDerivAt_sin 0).tendsto_slope_zero
    simpa [Complex.sin_zero, Complex.cos_zero] using h
  have hratio : Tendsto (fun z : ℂ => Complex.sin (w z) / w z)
      (𝓝[≠] c) (𝓝 1) := by
    have h := hsinSlope.comp hws
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using h
  have hcos : Tendsto (fun z : ℂ => Complex.cos (w z))
      (𝓝[≠] c) (𝓝 1) := by
    have h := Complex.continuous_cos.continuousAt.tendsto.comp hw0
    simpa [Function.comp_def] using h
  have hquot : Tendsto (fun z : ℂ =>
      α⁻¹ * (Complex.cos (w z) / (Complex.sin (w z) / w z)))
      (𝓝[≠] c) (𝓝 α⁻¹) := by
    have hdiv := hcos.div hratio (by norm_num : (1 : ℂ) ≠ 0)
    simpa using (tendsto_const_nhds.mul hdiv)
  apply hquot.congr'
  filter_upwards [hwne, hratio.eventually (isOpen_ne.mem_nhds (by norm_num : (1 : ℂ) ≠ 0))]
    with z hzw hratio_ne
  have hsin : Complex.sin (w z) ≠ 0 := by
    intro hs
    apply hratio_ne
    simp [hs]
  dsimp [w]
  rw [Complex.cot]
  field_simp [hα, hzw, hsin]

/-- The residue of `cot (π (z-c)/(2m))` is `2m/π`, for positive `m`. -/
theorem tendsto_sub_mul_scaled_cot (m : ℕ) (hm : 0 < m) (c : ℂ) :
    Tendsto (fun z : ℂ => (z - c) * Complex.cot
      ((Real.pi : ℂ) * (z - c) / (2 * (m : ℂ))))
      (𝓝[≠] c) (𝓝 ((2 * (m : ℂ)) / (Real.pi : ℂ))) := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hα : (Real.pi : ℂ) / (2 * (m : ℂ)) ≠ 0 := by
    apply div_ne_zero
    · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · exact mul_ne_zero (by norm_num) hmC
  have h := tendsto_sub_mul_cot_of_ne_zero hα (c := c)
  have hfun : (fun z : ℂ => (z - c) * Complex.cot
      ((Real.pi : ℂ) * (z - c) / (2 * (m : ℂ)))) =
      (fun z : ℂ => (z - c) * Complex.cot
        ((Real.pi : ℂ) / (2 * (m : ℂ)) * (z - c))) := by
    funext z
    congr 2
    field_simp [hmC]
  have hval : ((Real.pi : ℂ) / (2 * (m : ℂ)))⁻¹ =
      (2 * (m : ℂ)) / (Real.pi : ℂ) := by
    field_simp [hmC, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [hfun, ← hval]
  exact h

/-- The individual `k`th term in the finite kernel has residue equal to its
coefficient at `x=k`. -/
theorem cotangentKernelTerm_residue (m : ℕ) (hm : 0 < m)
    (χ : ℕ → ℂ) (k : ℕ) :
    Tendsto (fun z : ℂ => (z - (k : ℂ)) *
      (((Real.pi : ℂ) / (2 * (m : ℂ))) * χ k * quadraticPhase m k *
        Complex.cot ((Real.pi : ℂ) *
          ((z - (k : ℂ)) / (2 * (m : ℂ))))))
      (𝓝[≠] (k : ℂ)) (𝓝 (χ k * quadraticPhase m k)) := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hcot := tendsto_sub_mul_scaled_cot m hm (k : ℂ)
  have hscaled : Tendsto (fun z : ℂ => (z - (k : ℂ)) *
      Complex.cot ((Real.pi : ℂ) *
        ((z - (k : ℂ)) / (2 * (m : ℂ)))))
      (𝓝[≠] (k : ℂ)) (𝓝 ((2 * (m : ℂ)) / (Real.pi : ℂ))) := by
    apply hcot.congr'
    filter_upwards with z
    congr 2
    field_simp [hmC]
  let A : ℂ := (Real.pi : ℂ) / (2 * (m : ℂ)) * χ k * quadraticPhase m k
  have hmul : Tendsto (fun z : ℂ => A * ((z - (k : ℂ)) *
      Complex.cot ((Real.pi : ℂ) *
        ((z - (k : ℂ)) / (2 * (m : ℂ))))))
      (𝓝[≠] (k : ℂ)) (𝓝 (A * ((2 * (m : ℂ)) / (Real.pi : ℂ)))) := by
    exact tendsto_const_nhds.mul hscaled
  have hfun : (fun z : ℂ => (z - (k : ℂ)) *
      (((Real.pi : ℂ) / (2 * (m : ℂ))) * χ k * quadraticPhase m k *
        Complex.cot ((Real.pi : ℂ) *
          ((z - (k : ℂ)) / (2 * (m : ℂ)))))) =
      (fun z : ℂ => A * ((z - (k : ℂ)) *
        Complex.cot ((Real.pi : ℂ) *
          ((z - (k : ℂ)) / (2 * (m : ℂ)))))) := by
    funext z
    dsimp [A]
    ring
  have hval : A * ((2 * (m : ℂ)) / (Real.pi : ℂ)) =
      χ k * quadraticPhase m k := by
    dsimp [A]
    field_simp [hmC, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [hfun, ← hval]
  exact hmul

/-- If the sine in a cotangent denominator is nonzero at `c`, that cotangent
factor is continuous there; multiplication by `z-c` therefore has limit
zero. -/
theorem tendsto_sub_mul_cot_of_sin_ne_zero {α c d : ℂ}
    (hsin : Complex.sin (α * (c - d)) ≠ 0) :
    Tendsto (fun z : ℂ => (z - c) * Complex.cot (α * (z - d)))
      (𝓝[≠] c) (𝓝 0) := by
  have harg : ContinuousAt (fun z : ℂ => α * (z - d)) c := by
    fun_prop
  have hcos : ContinuousAt (fun z : ℂ => Complex.cos (α * (z - d))) c :=
    Complex.continuous_cos.continuousAt.comp harg
  have hsincont : ContinuousAt (fun z : ℂ => Complex.sin (α * (z - d))) c :=
    Complex.continuous_sin.continuousAt.comp harg
  have hcot : ContinuousAt (fun z : ℂ => Complex.cot (α * (z - d))) c := by
    change ContinuousAt (fun z : ℂ =>
      Complex.cos (α * (z - d)) / Complex.sin (α * (z - d))) c
    exact hcos.div hsincont hsin
  have hfactor : Tendsto (fun z : ℂ => Complex.cot (α * (z - d)))
      (𝓝[≠] c) (𝓝 (Complex.cot (α * (c - d)))) := by
    exact hcot.tendsto.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun z : ℂ => z - c) (𝓝[≠] c) (𝓝 0) := by
    have hcont : ContinuousAt (fun z : ℂ => z - c) c := by fun_prop
    have hnhds : Tendsto (fun z : ℂ => z - c) (𝓝 c) (𝓝 0) := by
      simpa using hcont.tendsto
    exact hnhds.mono_left (nhdsWithin_le_nhds : 𝓝[≠] c ≤ 𝓝 c)
  simpa using hid.mul hfactor

/-- For two distinct indices in one complete period of the kernel, the
cotangent term indexed by `j` is regular at the integer `n`. -/
theorem sineKernelArgument_ne_zero (m n j : ℕ) (hm : 0 < m)
    (hn : n ∈ Finset.Icc 1 (2 * m)) (hj : j ∈ Finset.Icc 1 (2 * m))
    (hnj : n ≠ j) :
    Complex.sin ((Real.pi : ℂ) *
      (((n : ℂ) - (j : ℂ)) / (2 * (m : ℂ)))) ≠ 0 := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hnb := Finset.mem_Icc.mp hn
  have hjb := Finset.mem_Icc.mp hj
  have hdiff_ne : (n : ℝ) - (j : ℝ) ≠ 0 := by
    intro h
    apply hnj
    exact_mod_cast (sub_eq_zero.mp h)
  have hdiff_lo : -2 * (m : ℝ) < (n : ℝ) - (j : ℝ) := by
    have hnk : (n : ℝ) ≥ 1 := by exact_mod_cast hnb.1
    have hjk : (j : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hjb.2
    linarith
  have hdiff_hi : (n : ℝ) - (j : ℝ) < 2 * (m : ℝ) := by
    have hnk : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnb.2
    have hjk : (j : ℝ) ≥ 1 := by exact_mod_cast hjb.1
    linarith
  let r : ℝ := Real.pi * ((n : ℝ) - (j : ℝ)) / (2 * (m : ℝ))
  have hrlo : -Real.pi < r := by
    dsimp [r]
    have hden : 0 < 2 * (m : ℝ) := by positivity
    rw [lt_div_iff₀ hden]
    nlinarith [Real.pi_pos, hdiff_lo]
  have hrhi : r < Real.pi := by
    dsimp [r]
    have hden : 0 < 2 * (m : ℝ) := by positivity
    rw [div_lt_iff₀ hden]
    nlinarith [Real.pi_pos, hdiff_hi]
  have hsinr : Real.sin r ≠ 0 := by
    intro hzero
    have hrzero := (Real.sin_eq_zero_iff_of_lt_of_lt hrlo hrhi).mp hzero
    dsimp [r] at hrzero
    have hnum : Real.pi * ((n : ℝ) - (j : ℝ)) = 0 := by
      rcases div_eq_zero_iff.mp hrzero with hnum | hden
      · exact hnum
      · exact False.elim ((by positivity : (2 * (m : ℝ)) ≠ 0) hden)
    have hdiff0 : (n : ℝ) - (j : ℝ) = 0 := (mul_eq_zero.mp hnum).resolve_left Real.pi_ne_zero
    exact hdiff_ne hdiff0
  have harg : (Real.pi : ℂ) *
      (((n : ℂ) - (j : ℂ)) / (2 * (m : ℂ))) = (r : ℂ) := by
    dsimp [r]
    push_cast
    ring
  rw [harg]
  simpa using (Complex.ofReal_ne_zero.mpr hsinr)

/-- At an integer index `n` in `1,...,2m`, every other cotangent summand
has zero residue. -/
theorem cotangentKernelTerm_other_residue (m n j : ℕ) (hm : 0 < m)
    (χ : ℕ → ℂ) (hn : n ∈ Finset.Icc 1 (2 * m))
    (hj : j ∈ Finset.Icc 1 (2 * m)) (hnj : n ≠ j) :
    Tendsto (fun z : ℂ => (z - (n : ℂ)) *
      (((Real.pi : ℂ) / (2 * (m : ℂ))) * χ j * quadraticPhase m j *
        Complex.cot ((Real.pi : ℂ) *
          ((z - (j : ℂ)) / (2 * (m : ℂ))))))
      (𝓝[≠] (n : ℂ)) (𝓝 0) := by
  have hsin := sineKernelArgument_ne_zero m n j hm hn hj hnj
  have hsin' : Complex.sin
      (((Real.pi : ℂ) / (2 * (m : ℂ))) * ((n : ℂ) - (j : ℂ))) ≠ 0 := by
    convert hsin using 1
    field_simp [show (m : ℂ) ≠ 0 from by exact_mod_cast (Nat.ne_of_gt hm)]
  have hcot := tendsto_sub_mul_cot_of_sin_ne_zero
    (α := (Real.pi : ℂ) / (2 * (m : ℂ))) (c := (n : ℂ)) (d := (j : ℂ)) hsin'
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  let A : ℂ := (Real.pi : ℂ) / (2 * (m : ℂ)) * χ j * quadraticPhase m j
  have hmul : Tendsto (fun z : ℂ => A * ((z - (n : ℂ)) *
        Complex.cot (((Real.pi : ℂ) / (2 * (m : ℂ))) * (z - (j : ℂ)))))
        (𝓝[≠] (n : ℂ)) (𝓝 (A * 0)) := by
    exact tendsto_const_nhds.mul hcot
  have hfun : (fun z : ℂ => (z - (n : ℂ)) *
        (((Real.pi : ℂ) / (2 * (m : ℂ))) * χ j * quadraticPhase m j *
          Complex.cot ((Real.pi : ℂ) *
            ((z - (j : ℂ)) / (2 * (m : ℂ)))))) =
        (fun z : ℂ => A * ((z - (n : ℂ)) *
          Complex.cot (((Real.pi : ℂ) / (2 * (m : ℂ))) * (z - (j : ℂ))))) := by
    funext z
    have harg : (Real.pi : ℂ) *
          ((z - (j : ℂ)) / (2 * (m : ℂ))) =
          ((Real.pi : ℂ) / (2 * (m : ℂ))) * (z - (j : ℂ)) := by
      field_simp [hmC]
    rw [harg]
    dsimp [A]
    ring
  rw [hfun]
  simpa [A] using hmul

/-- The complete finite cotangent kernel has the expected residue at each
integer index in its defining period. The proof combines the pole term with
the zero-residue limits of all other summands. -/
theorem cotangentKernel_residue (m n : ℕ) (hm : 0 < m)
    (χ : ℕ → ℂ) (hn : n ∈ Finset.Icc 1 (2 * m)) :
    Tendsto (fun z : ℂ => (z - (n : ℂ)) * cotangentKernel m χ z)
      (𝓝[≠] (n : ℂ)) (𝓝 (χ n * quadraticPhase m n)) := by
  let S := Finset.Icc 1 (2 * m)
  have hsum : Tendsto
      (fun z : ℂ => ∑ j ∈ S, (z - (n : ℂ)) *
        (((Real.pi : ℂ) / (2 * (m : ℂ))) * χ j * quadraticPhase m j *
          Complex.cot ((Real.pi : ℂ) *
            ((z - (j : ℂ)) / (2 * (m : ℂ))))))
      (𝓝[≠] (n : ℂ))
      (𝓝 (∑ j ∈ S, if j = n then χ j * quadraticPhase m j else 0)) := by
    apply tendsto_finsetSum
    intro j hj
    by_cases hjn : j = n
    · subst j
      simpa using cotangentKernelTerm_residue m hm χ n
    · simpa [hjn] using cotangentKernelTerm_other_residue m n j hm χ
        (by simpa [S] using hn) (by simpa [S] using hj) (Ne.symm hjn)
  have hsum_value :
      (∑ j ∈ S, if j = n then χ j * quadraticPhase m j else 0) =
        χ n * quadraticPhase m n := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro j hj hjn
      simp [hjn]
    · intro hnot
      exact False.elim (hnot (by simpa [S] using hn))
  have hdecomp :
      (fun z : ℂ => (z - (n : ℂ)) * cotangentKernel m χ z) =
      (fun z : ℂ => ∑ j ∈ S, (z - (n : ℂ)) *
        (((Real.pi : ℂ) / (2 * (m : ℂ))) * χ j * quadraticPhase m j *
          Complex.cot ((Real.pi : ℂ) *
            ((z - (j : ℂ)) / (2 * (m : ℂ)))))) := by
    funext z
    simp [cotangentKernel, S, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  rw [hdecomp]
  rw [← hsum_value]
  exact hsum

/-- Two conductor shifts restore the kernel, so its period is `2m`. -/
theorem cotangentKernel_period_two_m (m : ℕ) (hm : 0 < m)
    (χ : ℕ → ℂ) (hχ : ∀ n, χ (n + m) = χ n) (x : ℂ) :
    cotangentKernel m χ (x + (2 * m : ℕ)) = cotangentKernel m χ x := by
  have h1 := cotangentKernel_shift m hm χ hχ (x + (m : ℂ))
  have h2 := cotangentKernel_shift m hm χ hχ x
  have harg : x + (2 * m : ℕ) = (x + (m : ℂ)) + (m : ℂ) := by
    push_cast
    ring
  rw [harg, h1, h2]
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← pow_add, show m + m = 2 * m by omega, pow_mul]
    norm_num
  calc
    _ = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * cotangentKernel m χ x := by ring
    _ = cotangentKernel m χ x := by rw [hsign]; simp

/-- The quadratic phase is periodic under a shift by `2m`. -/
theorem quadraticPhase_period_two_m (m k : ℕ) (hm : 0 < m) :
    quadraticPhase m (k + 2 * m) = quadraticPhase m k := by
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← pow_add, show m + m = 2 * m by omega, pow_mul]
    norm_num
  rw [show k + 2 * m = (k + m) + m by omega,
    quadraticPhase_shift m (k + m) hm,
    quadraticPhase_shift m k hm]
  calc
    _ = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * quadraticPhase m k := by ring
    _ = quadraticPhase m k := by rw [hsign]; simp

/-- Iterated period of the quadratic phase. -/
theorem quadraticPhase_period_two_m_mul (m k q : ℕ) (hm : 0 < m) :
    quadraticPhase m (k + 2 * m * q) = quadraticPhase m k := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [show k + 2 * m * (q + 1) = (k + 2 * m * q) + 2 * m by
        rw [Nat.mul_succ]
        omega,
        quadraticPhase_period_two_m m (k + 2 * m * q) hm, ih]

/-- Iterated period of the character, derived from its defining conductor
periodicity. -/
theorem character_period_two_m_mul (m k q : ℕ) (χ : ℕ → ℂ)
    (hχ : ∀ n, χ (n + m) = χ n) :
    χ (k + 2 * m * q) = χ k := by
  have hstep (n : ℕ) : χ (n + 2 * m) = χ n := by
    rw [show n + 2 * m = (n + m) + m by omega, hχ, hχ]
  induction q with
  | zero => simp
  | succ q ih =>
      rw [show k + 2 * m * (q + 1) = (k + 2 * m * q) + 2 * m by
        rw [Nat.mul_succ]
        omega,
        hstep, ih]

/-- Iterated period of the cotangent kernel. -/
theorem cotangentKernel_period_two_m_mul (m q : ℕ) (hm : 0 < m)
    (χ : ℕ → ℂ) (hχ : ∀ n, χ (n + m) = χ n) (x : ℂ) :
    cotangentKernel m χ (x + (2 * m * q : ℕ)) = cotangentKernel m χ x := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [show 2 * m * (q + 1) = 2 * m * q + 2 * m by rw [Nat.mul_succ]]
      rw [show x + ((2 * m * q + 2 * m : ℕ) : ℂ) =
        (x + (2 * m * q : ℕ)) + (2 * m : ℕ) by push_cast; ring]
      rw [cotangentKernel_period_two_m m hm χ hχ, ih]

/-- The local residue formula extends to each translated copy of the basic
period. No new analytic condition is needed; only the character's defining
periodicity enters. -/
theorem cotangentKernel_residue_shift (m k q : ℕ) (hm : 0 < m)
    (χ : ℕ → ℂ) (hχ : ∀ n, χ (n + m) = χ n)
    (hk : k ∈ Finset.Icc 1 (2 * m)) :
    Tendsto (fun z : ℂ => (z - ((k + 2 * m * q : ℕ) : ℂ)) *
      cotangentKernel m χ z)
      (𝓝[≠] ((k + 2 * m * q : ℕ) : ℂ))
      (𝓝 (χ (k + 2 * m * q) * quadraticPhase m (k + 2 * m * q))) := by
  let d : ℕ := 2 * m * q
  have hlocal := cotangentKernel_residue m k hm χ hk
  have hperiod : ∀ z : ℂ, cotangentKernel m χ (z + (d : ℂ)) =
      cotangentKernel m χ z := by
    intro z
    simpa [d] using cotangentKernel_period_two_m_mul m q hm χ hχ z
  have hshift : Tendsto (fun z : ℂ => z - (d : ℂ))
      (𝓝[≠] ((k + d : ℕ) : ℂ)) (𝓝[≠] (k : ℂ)) := by
    apply (tendsto_nhdsWithin_iff).2
    constructor
    · have hcont : ContinuousAt (fun z : ℂ => z - (d : ℂ))
          ((k + d : ℕ) : ℂ) := by fun_prop
      have hbase := hcont.tendsto
      have hval : ((k + d : ℕ) : ℂ) - (d : ℂ) = (k : ℂ) := by
        push_cast
        dsimp [d]
        ring
      rw [hval] at hbase
      exact hbase.mono_left (nhdsWithin_le_nhds : 𝓝[≠] ((k + d : ℕ) : ℂ) ≤
        𝓝 ((k + d : ℕ) : ℂ))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
      intro hzk
      apply hz
      have hz_eq : z = ((k + d : ℕ) : ℂ) := by
        calc
          z = (z - (d : ℂ)) + (d : ℂ) := by ring
          _ = (k : ℂ) + (d : ℂ) := by rw [hzk]
          _ = ((k + d : ℕ) : ℂ) := by push_cast; ring
      exact hz_eq
  have hfun :
      (fun z : ℂ => (z - ((k + d : ℕ) : ℂ)) * cotangentKernel m χ z) =
        (fun z : ℂ => ((z - (d : ℂ)) - (k : ℂ)) *
          cotangentKernel m χ (z - (d : ℂ))) := by
    funext z
    have hK := hperiod (z - (d : ℂ))
    rw [show (z - (d : ℂ)) + (d : ℂ) = z by ring] at hK
    rw [hK]
    congr 1
    push_cast
    ring
  rw [hfun]
  have hcomp := hlocal.comp hshift
  have hvalue : χ (k + 2 * m * q) * quadraticPhase m (k + 2 * m * q) =
      χ k * quadraticPhase m k := by
    rw [character_period_two_m_mul m k q χ hχ,
      quadraticPhase_period_two_m_mul m k q hm]
  rw [hvalue]
  exact hcomp

/-- Every positive integer is a pole of the complete periodized kernel, with
residue given by the corresponding character coefficient. -/
theorem cotangentKernel_residue_all_positive (m n : ℕ) (hm : 0 < m)
    (χ : ℕ → ℂ) (hχ : ∀ r, χ (r + m) = χ r) (hn : 0 < n) :
    Tendsto (fun z : ℂ => (z - (n : ℂ)) * cotangentKernel m χ z)
      (𝓝[≠] (n : ℂ)) (𝓝 (χ n * quadraticPhase m n)) := by
  let P : ℕ := 2 * m
  let q : ℕ := (n - 1) / P
  let k : ℕ := (n - 1) % P + 1
  have hP : 0 < P := by dsimp [P]; omega
  have hklo : 1 ≤ k := by dsimp [k]; omega
  have hkhi : k ≤ P := by
    dsimp [k]
    have hrem := Nat.mod_lt (n - 1) hP
    omega
  have hindex : n = k + 2 * m * q := by
    have hdecomp := Nat.mod_add_div (n - 1) P
    dsimp [P] at hdecomp
    dsimp [k, q, P]
    omega
  have hlocal := cotangentKernel_residue_shift m k q hm χ hχ
    (Finset.mem_Icc.mpr ⟨hklo, by simpa [P] using hkhi⟩)
  simpa [hindex] using hlocal

/-- A Dirichlet character, viewed as a sequence on the natural numbers, is
periodic modulo its level. -/
theorem dirichletCharacter_nat_periodic (m : ℕ)
    (χ : DirichletCharacter ℂ m) (r : ℕ) :
    χ ((r + m : ℕ) : ZMod m) = χ (r : ZMod m) := by
  have hcast : ((r + m : ℕ) : ZMod m) = (r : ZMod m) := by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  exact congrArg χ hcast

/-- Translation law for the concrete cotangent kernel with a Mathlib
Dirichlet character. Its periodicity follows from the character level. -/
theorem dirichletCotangentKernel_shift (m : ℕ) (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) (x : ℂ) :
    cotangentKernel m (fun r => χ (r : ZMod m)) (x + (m : ℂ)) =
      (-1 : ℂ) ^ m * cotangentKernel m (fun r => χ (r : ZMod m)) x := by
  apply cotangentKernel_shift m hm (fun r => χ (r : ZMod m))
  intro r
  exact dirichletCharacter_nat_periodic m χ r

/-- The kernel-shift predicate for a genuine Dirichlet character, with no
separate periodicity hypothesis. -/
theorem dirichletCotangentKernel_has_shift (m : ℕ) (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) :
    KernelShift m (cotangentKernel m (fun r => χ (r : ZMod m))) := by
  intro x
  exact dirichletCotangentKernel_shift m hm χ x

/-- Remark 4.1 for a genuine Dirichlet character: shifting `N` by a
multiple of the conductor multiplies the leading coefficient by `(-1)^N`.
The character's periodicity is derived from its level. -/
theorem dirichletLeadingC0_shift_multiple (m k : ℕ) (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) (p : ℝ) :
    leadingC0 m (m * k) (cotangentKernel m (fun r => χ (r : ZMod m))) p =
      (-1 : ℂ) ^ (m * k) *
        leadingC0 m 0 (cotangentKernel m (fun r => χ (r : ZMod m))) p := by
  exact leadingC0_shift_multiple m k
    (cotangentKernel m (fun r => χ (r : ZMod m)))
    (dirichletCotangentKernel_has_shift m hm χ) p

/-- The residue theorem with a genuine Mathlib Dirichlet character as input.
Periodicity is derived from the character's level, rather than supplied as an
extra assumption. -/
theorem dirichletKernel_residue_all_positive (m n : ℕ) (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) (hn : 0 < n) :
    Tendsto (fun z : ℂ => (z - (n : ℂ)) *
      cotangentKernel m (fun r => χ (r : ZMod m)) z)
      (𝓝[≠] (n : ℂ))
      (𝓝 (χ (n : ZMod m) * quadraticPhase m n)) := by
  simpa using cotangentKernel_residue_all_positive m n hm
    (fun r => χ (r : ZMod m)) (dirichletCharacter_nat_periodic m χ) hn

/-- The Gaussian factor centered at the real saddle `δ`. -/
def saddleGaussian (m : ℕ) (δ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) *
    (z - (δ : ℂ)) ^ 2)

/-- The residue contribution at the integer `n`, including the Gaussian
factor and the quadratic phase from the cotangent kernel. -/
def incompleteResidueSummand (m : ℕ) (χ : DirichletCharacter ℂ m)
    (δ : ℝ) (n : ℕ) : ℂ :=
  χ (n : ZMod m) * Complex.exp ((Real.pi : ℂ) * Complex.I *
    (2 * (δ : ℂ) ^ 2 - 4 * (δ : ℂ) * (n : ℂ) + (n : ℂ) ^ 2) /
      (m : ℂ))

/-- At a pole, the Gaussian times the kernel's quadratic phase simplifies
to the phase appearing in the incomplete residue sum of Proposition 4.8. -/
theorem saddleGaussian_mul_quadraticPhase_at_nat (m n : ℕ) (hm : 0 < m)
    (δ : ℝ) :
    saddleGaussian m δ (n : ℂ) * quadraticPhase m n =
      Complex.exp ((Real.pi : ℂ) * Complex.I *
        (2 * (δ : ℂ) ^ 2 - 4 * (δ : ℂ) * (n : ℂ) + (n : ℂ) ^ 2) /
          (m : ℂ)) := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  rw [saddleGaussian, quadraticPhase, ← Complex.exp_add]
  congr 1
  field_simp [hmC]
  ring

/-- The full local residue of the Gaussian-weighted concrete kernel at a
positive integer. This is the individual summand in `R_{m,M}(δ)`. -/
theorem dirichletGaussianKernel_residue (m n : ℕ) (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) (hn : 0 < n) (δ : ℝ) :
    Tendsto (fun z : ℂ => (z - (n : ℂ)) *
      (saddleGaussian m δ z *
        cotangentKernel m (fun r => χ (r : ZMod m)) z))
      (𝓝[≠] (n : ℂ))
      (𝓝 (incompleteResidueSummand m χ δ n)) := by
  have hG : Tendsto (fun z : ℂ => saddleGaussian m δ z)
      (𝓝[≠] (n : ℂ)) (𝓝 (saddleGaussian m δ (n : ℂ))) := by
    have hcont : Continuous (saddleGaussian m δ) := by
      unfold saddleGaussian
      fun_prop
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hK := dirichletKernel_residue_all_positive m n hm χ hn
  have hfun : (fun z : ℂ => (z - (n : ℂ)) *
      (saddleGaussian m δ z *
        cotangentKernel m (fun r => χ (r : ZMod m)) z)) =
      fun z : ℂ => saddleGaussian m δ z *
        ((z - (n : ℂ)) *
          cotangentKernel m (fun r => χ (r : ZMod m)) z) := by
    funext z
    ring
  rw [hfun]
  have hmul := hG.mul hK
  have hval : saddleGaussian m δ (n : ℂ) *
      (χ (n : ZMod m) * quadraticPhase m n) =
        incompleteResidueSummand m χ δ n := by
    calc
      _ = χ (n : ZMod m) *
          (saddleGaussian m δ (n : ℂ) * quadraticPhase m n) := by ring
      _ = incompleteResidueSummand m χ δ n := by
        rw [saddleGaussian_mul_quadraticPhase_at_nat m n hm δ]
        rfl
  rw [hval] at hmul
  exact hmul

/-- Summing the local residues over the integers `M+1,…,M+m` gives exactly
the incomplete sum `R_{m,M}(δ)` from the manuscript. -/
def incompleteResidueSum (m M : ℕ) (χ : DirichletCharacter ℂ m)
    (δ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (M + 1) (M + m), incompleteResidueSummand m χ δ n

theorem incompleteResidueSum_eq_explicit (m M : ℕ)
    (χ : DirichletCharacter ℂ m) (δ : ℝ) :
    incompleteResidueSum m M χ δ =
      ∑ n ∈ Finset.Icc (M + 1) (M + m),
        χ (n : ZMod m) * Complex.exp ((Real.pi : ℂ) * Complex.I *
          (2 * (δ : ℂ) ^ 2 - 4 * (δ : ℂ) * (n : ℂ) + (n : ℂ) ^ 2) /
            (m : ℂ)) := by
  simp [incompleteResidueSum, incompleteResidueSummand]

#print axioms tendsto_sub_mul_cot_of_ne_zero
#print axioms tendsto_sub_mul_scaled_cot
#print axioms cotangentKernelTerm_residue
#print axioms cotangentKernel_residue
#print axioms cotangentKernel_residue_all_positive
#print axioms dirichletCharacter_nat_periodic
#print axioms dirichletCotangentKernel_shift
#print axioms dirichletCotangentKernel_has_shift
#print axioms dirichletLeadingC0_shift_multiple
#print axioms dirichletKernel_residue_all_positive
#print axioms saddleGaussian_mul_quadraticPhase_at_nat
#print axioms dirichletGaussianKernel_residue
#print axioms incompleteResidueSum_eq_explicit

end DirichletHeat.C0.CotangentResidue

end
