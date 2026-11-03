import C0.UniformC0Contour
import C0.UnitBranchJump
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Numerical end of the uniform `C₀` estimate

This file closes the elementary numerical estimates used to pass from the
explicit logarithmic bound to the constant `3.33` in the manuscript.
-/

set_option autoImplicit false

noncomputable section

namespace DirichletHeat.C0.UniformC0Numerical

open DirichletHeat.C0.UniformC0Contour
open DirichletHeat.C0.UniformC0LogBound
open DirichletHeat.C0.Prop48Remark42
open DirichletHeat.C0.FiniteFourier
open DirichletHeat.C0.UnitBranchJump
open DirichletHeat.C0.ContourShiftAlgebra
open DirichletHeat.C0.UniformC0Contour
open DirichletHeat.C0.CotangentResidue

private def logTenTerm (k : ℕ) : ℝ :=
  (2 : ℝ) * (1 / (2 * k + 1)) * ((9 : ℝ) / (9 + 2)) ^ (2 * k + 1)

private theorem log_ten_lower_precise :
    (230258 / 100000 : ℝ) < Real.log 10 := by
  have hs := Real.hasSum_log_one_add (a := (9 : ℝ)) (by norm_num)
  have hpartial :
      (∑ k ∈ Finset.range 100, logTenTerm k) ≤ Real.log 10 := by
    calc
      _ ≤ ∑' k : ℕ, logTenTerm k := by
        change (∑ k ∈ Finset.range 100,
            (2 : ℝ) * (1 / (2 * k + 1)) *
              ((9 : ℝ) / (9 + 2)) ^ (2 * k + 1)) ≤ _
        exact hs.summable.sum_le_tsum (Finset.range 100) (by
          intro k hk
          positivity)
      _ = Real.log 10 := by
        change (∑' k : ℕ, (2 : ℝ) * (1 / (2 * k + 1)) *
            ((9 : ℝ) / (9 + 2)) ^ (2 * k + 1)) = _
        simpa only [show (1 : ℝ) + 9 = 10 by norm_num] using hs.tsum_eq
  have hnum : (230258 / 100000 : ℝ) <
      ∑ k ∈ Finset.range 100, logTenTerm k := by
    norm_num [logTenTerm, Finset.sum_range_succ]
  exact hnum.trans_le hpartial

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem harmonic_10000_upper :
    (harmonic 10000 : ℝ) < 9787607 / 1000000 := by
  norm_num [harmonic]

private theorem eulerMascheroni_upper_precise :
    Real.eulerMascheroniConstant < 5773 / 10000 := by
  have hgamma := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 10000
  have hseq : Real.eulerMascheroniSeq' 10000 =
      (harmonic 10000 : ℝ) - Real.log 10000 := by
    change (if (10000 : ℕ) = 0 then 2 else
      (harmonic 10000 : ℝ) - Real.log 10000) = _
    rw [if_neg (by norm_num : (10000 : ℕ) ≠ 0)]
  have hlog : (921032 / 100000 : ℝ) < Real.log 10000 := by
    rw [show (10000 : ℝ) = 10 ^ 4 by norm_num, Real.log_pow]
    nlinarith [log_ten_lower_precise]
  rw [hseq] at hgamma
  have hH := harmonic_10000_upper
  nlinarith

private theorem exp_le_inv_one_sub {x : ℝ} (_hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    Real.exp x ≤ (1 - x)⁻¹ := by
  have hy : 0 < 1 - x := by linarith
  have hlog := Real.log_le_sub_one_of_pos hy
  have harg : x ≤ -Real.log (1 - x) := by linarith
  calc
    Real.exp x ≤ Real.exp (-Real.log (1 - x)) := Real.exp_le_exp.mpr harg
    _ = (1 - x)⁻¹ := by rw [Real.exp_neg, Real.exp_log hy]

private theorem log_pi_upper :
    Real.log Real.pi < 11454122888 / 10000000000 := by
  have hratioPos : 0 < Real.pi / 3 := by positivity
  have hratioOne : 1 < Real.pi / 3 := by nlinarith [Real.pi_gt_three]
  have hratioUpper : Real.pi / 3 < 1047198 / 1000000 := by
    nlinarith [Real.pi_lt_d6]
  have hroot : Real.sqrt (Real.pi / 3) < 10234 / 10000 := by
    have hrootPos : 0 ≤ Real.sqrt (Real.pi / 3) := Real.sqrt_nonneg _
    have hsquare : Real.sqrt (Real.pi / 3) ^ 2 = Real.pi / 3 :=
      Real.sq_sqrt (by positivity)
    nlinarith [hsquare]
  have hlogRoot : Real.log (Real.sqrt (Real.pi / 3)) ≤
      Real.sqrt (Real.pi / 3) - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hratioPos)
  have hlogRatio : Real.log (Real.pi / 3) < 468 / 10000 := by
    have hlogSqrt := Real.log_sqrt (le_of_lt hratioPos)
    rw [hlogSqrt] at hlogRoot
    nlinarith
  have hlogFactor : Real.log Real.pi =
      Real.log 3 + Real.log (Real.pi / 3) := by
    have heq : (3 : ℝ) * (Real.pi / 3) = Real.pi := by ring
    rw [← heq, Real.log_mul (by norm_num) (ne_of_gt hratioPos)]
    ring
  rw [hlogFactor]
  linarith [Real.log_three_lt_d9]

private theorem normalized_tail_small (m : ℕ) (hm : 3 ≤ m) :
    Real.sqrt 2 * Real.exp (-2 * Real.pi * (m : ℝ)) /
        (2 * Real.pi ^ 2 * Real.sqrt (m : ℝ)) < 1 / 1000000 := by
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi18 : 18 < 2 * Real.pi * (m : ℝ) := by
    nlinarith [Real.pi_gt_three]
  have hexp18 : (2 : ℝ) ^ 18 < Real.exp 18 := by
    have hpow : (2 : ℝ) ^ 18 < Real.exp 1 ^ 18 := by
      exact (pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num : 0 ≤ (2 : ℝ))
        (by norm_num : (18 : ℕ) ≠ 0))
    have hrewrite : Real.exp 18 = Real.exp 1 ^ 18 := by
      rw [show (18 : ℝ) = (18 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    rw [hrewrite]
    exact hpow
  have hexpmono : Real.exp 18 < Real.exp (2 * Real.pi * (m : ℝ)) :=
    Real.exp_strictMono hpi18
  have hden : (2 : ℝ) ^ 18 < Real.exp (2 * Real.pi * (m : ℝ)) :=
    hexp18.trans hexpmono
  have hdecay : Real.exp (-2 * Real.pi * (m : ℝ)) < 1 / (2 : ℝ) ^ 18 := by
    rw [show -2 * Real.pi * (m : ℝ) = -(2 * Real.pi * (m : ℝ)) by ring,
      Real.exp_neg]
    have hinv := (inv_lt_inv₀ (Real.exp_pos _) (by positivity : 0 < (2 : ℝ) ^ 18)).2 hden
    simpa [one_div] using hinv
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnonneg := Real.sqrt_nonneg 2
    nlinarith
  have hsqrtm : 1 ≤ Real.sqrt (m : ℝ) := by
    have hsquare : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hnonneg := Real.sqrt_nonneg (m : ℝ)
    nlinarith
  have hpiLower : 3 ≤ Real.pi := Real.pi_gt_three.le
  have hdenLower : 18 ≤ 2 * Real.pi ^ 2 * Real.sqrt (m : ℝ) := by
    nlinarith [sq_nonneg (Real.pi - 3)]
  have hnum : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hdecayNonneg : 0 ≤ Real.exp (-2 * Real.pi * (m : ℝ)) :=
    (Real.exp_pos _).le
  have hfrac : Real.sqrt 2 * Real.exp (-2 * Real.pi * (m : ℝ)) /
      (2 * Real.pi ^ 2 * Real.sqrt (m : ℝ)) ≤
      ((3 / 2 : ℝ) * (1 / (2 : ℝ) ^ 18)) / 18 := by
    have hbase : 0 ≤ (3 / 2 : ℝ) * (1 / (2 : ℝ) ^ 18) := by positivity
    have hsmall : Real.sqrt 2 * Real.exp (-2 * Real.pi * (m : ℝ)) ≤
        (3 / 2 : ℝ) * (1 / (2 : ℝ) ^ 18) := by
      calc
        _ ≤ (3 / 2 : ℝ) * Real.exp (-2 * Real.pi * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hsqrt2.le hdecayNonneg
        _ ≤ _ := mul_le_mul_of_nonneg_left hdecay.le (by norm_num)
    have hdenInv : 1 / (2 * Real.pi ^ 2 * Real.sqrt (m : ℝ)) ≤ 1 / 18 :=
      one_div_le_one_div_of_le (by norm_num) hdenLower
    calc
      _ = (Real.sqrt 2 * Real.exp (-2 * Real.pi * (m : ℝ))) /
          (2 * Real.pi ^ 2 * Real.sqrt (m : ℝ)) := rfl
      _ ≤ ((3 / 2 : ℝ) * (1 / (2 : ℝ) ^ 18)) /
          (2 * Real.pi ^ 2 * Real.sqrt (m : ℝ)) :=
        div_le_div_of_nonneg_right hsmall (by positivity)
      _ ≤ ((3 / 2 : ℝ) * (1 / (2 : ℝ) ^ 18)) / 18 :=
        div_le_div_of_nonneg_left hbase (by positivity) hdenLower
  have hn : ((3 / 2 : ℝ) * (1 / (2 : ℝ) ^ 18)) / 18 < 1 / 1000000 := by
    norm_num
  exact hfrac.trans_lt hn

private def phiCap : ℝ := 3535534 / 10000000
private def piLowerCap : ℝ := 3141592 / 1000000
private def logTwoCap : ℝ := 6931471808 / 10000000000
private def logTenCap : ℝ := 23025850934 / 10000000000
private def logPiCap : ℝ := 11454122888 / 10000000000
private def gammaCap : ℝ := 5773 / 10000
private def tailCap : ℝ := 1 / 1000000

private def numeratorCap (logmCap : ℝ) : ℝ :=
  1 + (logTwoCap + logPiCap + logmCap) / 2 + gammaCap / 2 + logTwoCap

private def normalizedCap (E logmCap : ℝ) : ℝ :=
  E * (phiCap + numeratorCap logmCap / piLowerCap + tailCap)

private theorem sqrt_two_cap : Real.sqrt 2 / 4 < phiCap := by
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hsquare : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hup : Real.sqrt 2 < 14142136 / 10000000 := by nlinarith
  dsimp [phiCap]
  nlinarith

private theorem log_ten_upper_precise :
    Real.log 10 < logTenCap := by
  rw [Real.log_ten_eq]
  have h2 := Real.log_two_lt_d9
  have h5 := Real.log_five_lt_d9
  dsimp [logTenCap]
  norm_num at h2 h5 ⊢
  linarith

private theorem log_two_upper_precise : Real.log 2 < logTwoCap := by
  have h := Real.log_two_lt_d9
  dsimp [logTwoCap]
  norm_num at h ⊢
  linarith

private theorem logm_le_of_nat_le (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n)
    (B : ℝ) (hn : Real.log (n : ℝ) ≤ B) : Real.log (m : ℝ) ≤ B := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  exact (Real.log_le_log hmR hmnR).trans hn

private theorem log8_cap : Real.log 8 ≤ 3 * logTwoCap := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
  have h := log_two_upper_precise
  dsimp [logTwoCap] at h ⊢
  nlinarith

private theorem log100_cap : Real.log 100 ≤ 2 * logTenCap := by
  rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.log_pow]
  have h := log_ten_upper_precise
  dsimp [logTenCap] at h ⊢
  nlinarith

private theorem log1000_cap : Real.log 1000 ≤ 3 * logTenCap := by
  rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, Real.log_pow]
  have h := log_ten_upper_precise
  dsimp [logTenCap] at h ⊢
  nlinarith

private theorem log10000_cap : Real.log 10000 ≤ 4 * logTenCap := by
  rw [show (10000 : ℝ) = 10 ^ 4 by norm_num, Real.log_pow]
  have h := log_ten_upper_precise
  dsimp [logTenCap] at h ⊢
  nlinarith

private theorem log100000_cap : Real.log 100000 ≤ 5 * logTenCap := by
  rw [show (100000 : ℝ) = 10 ^ 5 by norm_num, Real.log_pow]
  have h := log_ten_upper_precise
  dsimp [logTenCap] at h ⊢
  nlinarith

private theorem log400000_cap :
    Real.log 400000 ≤ 2 * logTwoCap + 5 * logTenCap := by
  have heq : (400000 : ℝ) = 2 ^ 2 * 10 ^ 5 := by norm_num
  rw [heq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow,
    Real.log_pow]
  have h2 := log_two_upper_precise
  have h10 := log_ten_upper_precise
  dsimp [logTwoCap, logTenCap] at h2 h10 ⊢
  nlinarith

private theorem conductor_exp_upper (m L : ℕ) (hm : 0 < m)
    (hLm : L ≤ m) (hL3 : 3 ≤ L) :
    Real.exp (Real.pi / (4 * (m : ℝ))) ≤
      (1 - 4 / (5 * (L : ℝ)))⁻¹ := by
  have hLR : 0 < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hL3)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hpi : Real.pi < 16 / 5 := by nlinarith [Real.pi_lt_d2]
  have hLmR : (L : ℝ) ≤ (m : ℝ) := by exact_mod_cast hLm
  have harg : Real.pi / (4 * (m : ℝ)) < 4 / (5 * (L : ℝ)) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    have hpiL := mul_lt_mul_of_pos_right hpi (show 0 < 5 * (L : ℝ) by positivity)
    nlinarith
  have harg_nonneg : 0 ≤ Real.pi / (4 * (m : ℝ)) := by positivity
  have hcap_nonneg : 0 ≤ 4 / (5 * (L : ℝ)) := by positivity
  have hcap_lt : 4 / (5 * (L : ℝ)) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    have hLlarge : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL3
    nlinarith
  calc
    Real.exp (Real.pi / (4 * (m : ℝ))) ≤
        Real.exp (4 / (5 * (L : ℝ))) := Real.exp_le_exp.mpr harg.le
    _ ≤ (1 - 4 / (5 * (L : ℝ)))⁻¹ :=
      exp_le_inv_one_sub hcap_nonneg hcap_lt

private theorem normalized_bound_of_caps (m : ℕ) (hm3 : 3 ≤ m)
    (logmCap E : ℝ) (hlogm : Real.log (m : ℝ) ≤ logmCap)
    (hexp : Real.exp (Real.pi / (4 * (m : ℝ))) ≤ E)
    (hfinal : normalizedCap E logmCap < 333 / 100) :
    uniformC0Bound m / Real.sqrt (m : ℝ) < 333 / 100 := by
  have hm : 0 < m := by omega
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hlog2 := log_two_upper_precise
  have hlogpi := log_pi_upper
  have hgamma := eulerMascheroni_upper_precise
  have hpiLower : piLowerCap ≤ Real.pi := by
    have hp := Real.pi_gt_d6.le
    norm_num [piLowerCap] at hp ⊢
    exact hp
  have hlogprod :
      Real.log (2 * Real.pi * (m : ℝ)) ≤
        logTwoCap + logPiCap + logmCap := by
    have heq : (2 : ℝ) * Real.pi * (m : ℝ) = (2 * Real.pi) * (m : ℝ) := by ring
    rw [heq, Real.log_mul (by positivity) (ne_of_gt hmR),
      Real.log_mul (by norm_num) (ne_of_gt Real.pi_pos)]
    dsimp [logTwoCap, logPiCap] at hlog2 hlogpi ⊢
    linarith
  have hnum :
      1 + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (m : ℝ)) +
          Real.eulerMascheroniConstant / 2 + Real.log 2 ≤ numeratorCap logmCap := by
    dsimp [numeratorCap, gammaCap]
    nlinarith
  have hnum_nonneg :
      0 ≤ 1 + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (m : ℝ)) +
          Real.eulerMascheroniConstant / 2 + Real.log 2 := by
    have harg : 1 ≤ 2 * Real.pi * (m : ℝ) := by
      have hmR3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      have hprod : (3 : ℝ) * 3 ≤ Real.pi * (m : ℝ) :=
        mul_le_mul (le_of_lt Real.pi_gt_three) hmR3 (by norm_num) (by positivity)
      nlinarith
    have hlogarg : 0 ≤ Real.log (2 * Real.pi * (m : ℝ)) := Real.log_nonneg harg
    have hlog2nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hgammanonneg : 0 ≤ Real.eulerMascheroniConstant := by
      linarith [Real.one_half_lt_eulerMascheroniConstant]
    positivity
  have hlogm_nonneg : 0 ≤ Real.log (m : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ m)
  have hlogmCap_nonneg : 0 ≤ logmCap := le_trans hlogm_nonneg hlogm
  have hnumcap_nonneg : 0 ≤ numeratorCap logmCap := by
    dsimp [numeratorCap, logTwoCap, logPiCap, gammaCap]
    positivity
  have hsecond :
      (1 + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (m : ℝ)) +
          Real.eulerMascheroniConstant / 2 + Real.log 2) / Real.pi ≤
        numeratorCap logmCap / piLowerCap := by
    calc
      _ = (1 + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (m : ℝ)) +
          Real.eulerMascheroniConstant / 2 + Real.log 2) * (1 / Real.pi) := by ring
      _ ≤ numeratorCap logmCap * (1 / Real.pi) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
      _ ≤ numeratorCap logmCap * (1 / piLowerCap) :=
        mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (by norm_num [piLowerCap]) hpiLower) hnumcap_nonneg
      _ = numeratorCap logmCap / piLowerCap := by ring
  have hphiStrict :
      (m.totient : ℝ) / (2 * Real.sqrt 2 * (m : ℝ)) < phiCap := by
    have htot : (m.totient : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.totient_le m
    have hquot : (m.totient : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hmR).2 htot
    have hrecip : 1 / (2 * Real.sqrt 2) = Real.sqrt 2 / 4 := by
      have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
      field_simp [hs]
      nlinarith [hsq]
    calc
      _ = ((m.totient : ℝ) / (m : ℝ)) * (1 / (2 * Real.sqrt 2)) := by
        field_simp [ne_of_gt hmR]
      _ ≤ 1 * (1 / (2 * Real.sqrt 2)) :=
        mul_le_mul_of_nonneg_right hquot (by positivity)
      _ = Real.sqrt 2 / 4 := by rw [hrecip]; ring
      _ < phiCap := sqrt_two_cap
  have hphi := hphiStrict.le
  have htail := normalized_tail_small m hm3
  have hin :
      (m.totient : ℝ) / (2 * Real.sqrt 2 * (m : ℝ)) +
        (1 + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (m : ℝ)) +
          Real.eulerMascheroniConstant / 2 + Real.log 2) / Real.pi +
        Real.sqrt 2 * Real.exp (-2 * Real.pi * (m : ℝ)) /
          (2 * Real.pi ^ 2 * Real.sqrt (m : ℝ)) ≤
      phiCap + numeratorCap logmCap / piLowerCap + tailCap := by
    have htail' := htail.le
    dsimp [tailCap]
    linarith [hphi, hsecond]
  have hnorm := uniformC0Bound_normalized_log m hm
  have hbase_nonneg :
      0 ≤ phiCap + numeratorCap logmCap / piLowerCap + tailCap := by
    have hpiCapPos : 0 < piLowerCap := by norm_num [piLowerCap]
    have hphiCapPos : 0 ≤ phiCap := by norm_num [phiCap]
    have htailCapPos : 0 ≤ tailCap := by norm_num [tailCap]
    have hquotPos : 0 ≤ numeratorCap logmCap / piLowerCap :=
      div_nonneg hnumcap_nonneg hpiCapPos.le
    linarith
  calc
    uniformC0Bound m / Real.sqrt (m : ℝ) ≤
        Real.exp (Real.pi / (4 * (m : ℝ))) *
          ((m.totient : ℝ) / (2 * Real.sqrt 2 * (m : ℝ)) +
            (1 + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (m : ℝ)) +
              Real.eulerMascheroniConstant / 2 + Real.log 2) / Real.pi +
            Real.sqrt 2 * Real.exp (-2 * Real.pi * (m : ℝ)) /
              (2 * Real.pi ^ 2 * Real.sqrt (m : ℝ))) := hnorm
    _ ≤ Real.exp (Real.pi / (4 * (m : ℝ))) *
        (phiCap + numeratorCap logmCap / piLowerCap + tailCap) :=
      mul_le_mul_of_nonneg_left hin (Real.exp_pos _).le
    _ ≤ E * (phiCap + numeratorCap logmCap / piLowerCap + tailCap) := by
      exact mul_le_mul_of_nonneg_right hexp hbase_nonneg
    _ < 333 / 100 := by
      simpa [normalizedCap] using hfinal

private theorem normalized_bound_case (m L U : ℕ) (logmCap E : ℝ)
    (hm3 : 3 ≤ m) (hL3 : 3 ≤ L) (hmL : L ≤ m) (hmU : m ≤ U)
    (hlogU : Real.log (U : ℝ) ≤ logmCap)
    (hExpCap : (1 - 4 / (5 * (L : ℝ)))⁻¹ ≤ E)
    (hfinal : normalizedCap E logmCap < 333 / 100) :
    uniformC0Bound m / Real.sqrt (m : ℝ) < 333 / 100 := by
  have hm : 0 < m := by omega
  have hlogm := logm_le_of_nat_le m U hm hmU logmCap hlogU
  have hExp := conductor_exp_upper m L hm hmL hL3
  exact normalized_bound_of_caps m hm3 logmCap E hlogm (hExp.trans hExpCap) hfinal

/-- The explicit logarithmic bound is strictly below `3.33` throughout the
conductor range in the manuscript. All logarithmic, Euler-constant,
exponential, and finite-range estimates are proved in this file. -/
theorem uniformC0Bound_normalized_lt_333 (m : ℕ) (hm3 : 3 ≤ m)
    (hm400 : m ≤ 400000) :
    uniformC0Bound m / Real.sqrt (m : ℝ) < 333 / 100 := by
  by_cases hm7 : m ≤ 7
  · apply normalized_bound_case m 3 8 (3 * logTwoCap) (15 / 11) hm3
      (by norm_num) (by omega) (by omega) log8_cap (by norm_num) (by norm_num [normalizedCap,
        numeratorCap, phiCap, piLowerCap, logTwoCap, logPiCap, gammaCap, tailCap])
  · by_cases hm99 : m ≤ 99
    · apply normalized_bound_case m 8 100 (2 * logTenCap) (10 / 9) hm3
        (by norm_num) (by omega) (by omega) log100_cap (by norm_num) (by norm_num [normalizedCap,
          numeratorCap, phiCap, piLowerCap, logTwoCap, logTenCap, logPiCap,
          gammaCap, tailCap])
    · by_cases hm999 : m ≤ 999
      · apply normalized_bound_case m 100 1000 (3 * logTenCap) (125 / 124) hm3
          (by norm_num) (by omega) (by omega) log1000_cap (by norm_num) (by norm_num [normalizedCap,
            numeratorCap, phiCap, piLowerCap, logTwoCap, logTenCap, logPiCap,
            gammaCap, tailCap])
      · by_cases hm9999 : m ≤ 9999
        · apply normalized_bound_case m 1000 10000 (4 * logTenCap)
            (1250 / 1249) hm3 (by norm_num) (by omega) (by omega) log10000_cap
            (by norm_num) (by norm_num [normalizedCap, numeratorCap, phiCap,
              piLowerCap, logTwoCap, logTenCap, logPiCap, gammaCap, tailCap])
        · by_cases hm99999 : m ≤ 99999
          · apply normalized_bound_case m 10000 100000 (5 * logTenCap)
              (12500 / 12499) hm3 (by norm_num) (by omega) (by omega) log100000_cap
              (by norm_num) (by norm_num [normalizedCap, numeratorCap, phiCap,
                piLowerCap, logTwoCap, logTenCap, logPiCap, gammaCap, tailCap])
          · apply normalized_bound_case m 100000 400000
              (2 * logTwoCap + 5 * logTenCap) (125000 / 124999) hm3
              (by norm_num) (by omega) (by omega) log400000_cap (by norm_num)
              (by norm_num [normalizedCap, numeratorCap, phiCap, piLowerCap,
                logTwoCap, logTenCap, logPiCap, gammaCap, tailCap])

/-- The fixed-branch leading coefficient satisfies the numerical bound
stated in Theorem 4.11 for every primitive real character in the certified
conductor range. -/
theorem leadingC0_norm_lt_333_sqrt
    (m N M : ℕ) (hm3 : 3 ≤ m) (hm400 : m ≤ 400000)
    (χ : DirichletCharacter ℂ m) (p : ℝ)
    (hδ₀ : (M : ℝ) < (N : ℝ) + ((m : ℝ) - p) / 2)
    (hδ₁ : (N : ℝ) + ((m : ℝ) - p) / 2 < (M : ℝ) + 1) :
    ‖leadingC0 m N (cotangentKernel m (fun k => χ (k : ZMod m))) p‖ <
      (333 / 100 : ℝ) * Real.sqrt (m : ℝ) := by
  have hm : 0 < m := by omega
  have hcontour := leadingC0_norm_le_uniformC0Bound m N M hm χ p hδ₀ hδ₁
  have hnormalized := uniformC0Bound_normalized_lt_333 m hm3 hm400
  have hsqrt : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hscaled : uniformC0Bound m < (333 / 100 : ℝ) * Real.sqrt (m : ℝ) :=
    (div_lt_iff₀ hsqrt).mp hnormalized
  exact hcontour.trans_lt hscaled

private theorem leadingC0_phase_norm_one :
    ‖Complex.exp (-Complex.I * (Real.pi : ℂ) / 8)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

/-- Shifting both the Gaussian center and contour by one full `2m` period
does not change the fixed contour integral when the kernel has period `2m`.
This lets us treat the right lateral value at the initial crossing `M=0`
without adding a positivity assumption on the branch index. -/
private theorem fixedGaussianShiftContour_delta_period_two_m
    (m : ℕ) (W : ℂ → ℂ) (hW : ∀ z,
      W (z + (2 * m : ℕ)) = W z) (δ : ℂ) (s : ℝ) :
    fixedGaussianShiftContour m W (δ + (2 * m : ℕ)) s =
      fixedGaussianShiftContour m W δ s := by
  unfold fixedGaussianShiftContour
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with u
  simp only [fixedGaussianShiftIntegrand]
  rw [show δ + (2 * m : ℕ) + (s : ℂ) + lineDirection * (u : ℂ) =
      (δ + (s : ℂ) + lineDirection * (u : ℂ)) + (2 * m : ℕ) by
        push_cast
        ring]
  rw [hW]

/-- The concrete Dirichlet cotangent kernel has the `2m` period needed to
translate the endpoint contour. Its character periodicity follows from the
quotient-valued definition of a Dirichlet character. -/
private theorem characterCotangentKernel_period_two_m
    (m : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m) (z : ℂ) :
    cotangentKernel m (fun n => χ (n : ZMod m)) (z + (2 * m : ℕ)) =
      cotangentKernel m (fun n => χ (n : ZMod m)) z := by
  apply cotangentKernel_period_two_m m hm
  intro n
  rw [Nat.cast_add, ZMod.natCast_self, add_zero]

/-- The left-hand lateral value at every nonnegative branch crossing obeys
the same numerical bound. Its fixed contour is the midpoint line of branch
`M`, including when the saddle is at the lower endpoint. -/
theorem leadingC0_left_lateral_norm_lt_333_sqrt
    (m M : ℕ) (hm3 : 3 ≤ m) (hm400 : m ≤ 400000)
    (χ : DirichletCharacter ℂ m) :
    ‖leadingC0_left_lateral_at_integer m M χ‖ <
      (333 / 100 : ℝ) * Real.sqrt (m : ℝ) := by
  have hm : 0 < m := by omega
  have hcontour :
      ‖fixedGaussianShiftContour m
          (cotangentKernel m (fun k => χ (k : ZMod m)))
          (M : ℂ) (1 / 2 : ℝ)‖ ≤ uniformC0Bound m := by
    apply fixedMidpointContour_norm_le_uniformC0Bound m M hm χ
      (M : ℝ) (1 / 2 : ℝ)
    · norm_num
    · norm_num
  have hnorm : ‖leadingC0_left_lateral_at_integer m M χ‖ ≤ uniformC0Bound m := by
    unfold leadingC0_left_lateral_at_integer
    rw [norm_mul, leadingC0_phase_norm_one, one_mul]
    exact hcontour
  have hnormalized := uniformC0Bound_normalized_lt_333 m hm3 hm400
  have hsqrt : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hscaled : uniformC0Bound m < (333 / 100 : ℝ) * Real.sqrt (m : ℝ) :=
    (div_lt_iff₀ hsqrt).mp hnormalized
  exact hnorm.trans_lt hscaled

/-- The right-hand lateral value at every nonnegative integer crossing obeys
the same bound. At positive crossings we use the preceding branch; at `M=0`
we translate the contour by one period `2m` and use the nonnegative branch
with index `2m-1`. -/
theorem leadingC0_right_lateral_norm_lt_333_sqrt
    (m M : ℕ) (hm3 : 3 ≤ m) (hm400 : m ≤ 400000)
    (χ : DirichletCharacter ℂ m) :
    ‖leadingC0_right_lateral_at_integer m M χ‖ <
      (333 / 100 : ℝ) * Real.sqrt (m : ℝ) := by
  have hm : 0 < m := by omega
  have hcontour :
      ‖fixedGaussianShiftContour m
          (cotangentKernel m (fun k => χ (k : ZMod m)))
          (M : ℂ) (-1 / 2 : ℝ)‖ ≤ uniformC0Bound m := by
    by_cases hM : M = 0
    · subst M
      have hperiod := fixedGaussianShiftContour_delta_period_two_m m
        (cotangentKernel m (fun k => χ (k : ZMod m)))
        (characterCotangentKernel_period_two_m m hm χ) (0 : ℂ) (-1 / 2 : ℝ)
      have hcontourMidReal :
          ‖fixedGaussianShiftContour m
              (cotangentKernel m (fun k => χ (k : ZMod m)))
              ((2 * (m : ℝ) : ℝ) : ℂ) (-1 / 2 : ℝ)‖ ≤
            uniformC0Bound m := by
        apply fixedMidpointContour_norm_le_uniformC0Bound m (2 * m - 1) hm χ
          (2 * m : ℝ) (-1 / 2 : ℝ)
        · have hMcast : ((2 * m - 1 : ℕ) : ℝ) + 1 = (2 * m : ℝ) := by
            have hnat : 2 * m - 1 + 1 = 2 * m := Nat.sub_add_cancel (by omega)
            exact_mod_cast hnat
          linarith
        · norm_num
      have h2cast : ((2 * (m : ℝ) : ℝ) : ℂ) = 2 * (m : ℂ) := by
        push_cast
        ring
      have hcontourShifted :
          ‖fixedGaussianShiftContour m
              (cotangentKernel m (fun k => χ (k : ZMod m)))
              (2 * (m : ℂ)) (-1 / 2 : ℝ)‖ ≤ uniformC0Bound m := by
        rw [← h2cast]
        exact hcontourMidReal
      have hperiod' :
          fixedGaussianShiftContour m
              (cotangentKernel m (fun k => χ (k : ZMod m)))
              (2 * m : ℂ) (-1 / 2 : ℝ) =
            fixedGaussianShiftContour m
              (cotangentKernel m (fun k => χ (k : ZMod m)))
              (0 : ℂ) (-1 / 2 : ℝ) := by
        simpa using hperiod
      calc
        _ = ‖fixedGaussianShiftContour m
              (cotangentKernel m (fun k => χ (k : ZMod m)))
              (0 : ℂ) (-1 / 2 : ℝ)‖ := by rw [Nat.cast_zero]
        _ = ‖fixedGaussianShiftContour m
              (cotangentKernel m (fun k => χ (k : ZMod m)))
              (2 * (m : ℂ)) (-1 / 2 : ℝ)‖ := by rw [← hperiod']
        _ ≤ uniformC0Bound m := hcontourShifted
    · have hM : 1 ≤ M := by omega
      have hMnat : M = (M - 1) + 1 :=
        (Nat.sub_add_cancel hM).symm
      have hMcast : (M : ℝ) = ((M - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast hMnat
      apply fixedMidpointContour_norm_le_uniformC0Bound m (M - 1) hm χ
        (M : ℝ) (-1 / 2 : ℝ)
      · rw [hMcast]
        ring
      · norm_num
  have hnorm : ‖leadingC0_right_lateral_at_integer m M χ‖ ≤ uniformC0Bound m := by
    unfold leadingC0_right_lateral_at_integer
    rw [norm_mul, leadingC0_phase_norm_one, one_mul]
    exact hcontour
  have hnormalized := uniformC0Bound_normalized_lt_333 m hm3 hm400
  have hsqrt : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hscaled : uniformC0Bound m < (333 / 100 : ℝ) * Real.sqrt (m : ℝ) :=
    (div_lt_iff₀ hsqrt).mp hnormalized
  exact hnorm.trans_lt hscaled

end DirichletHeat.C0.UniformC0Numerical
