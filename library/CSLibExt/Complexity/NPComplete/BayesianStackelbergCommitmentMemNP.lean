/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BayesianStackelbergCommitmentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Analysis.Convex.LinearProgrammingSmallWitness
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Bayesian Stackelberg commitment belongs to NP

Fixing one response per type gives a linear program as described in
`BayesianStackelbergCommitmentDefs`. We include the threshold among the constraints, clear
the denominators, and homogenise using the sum of the leader weights. For a well-formed,
feasible game, `complete` constructs a nonzero vector of natural weights and a list of
responses whose combined encoding has length polynomially bounded in the length of the
canonical game encoding. The verifier checks the signed inequalities using pairs of naturals
and loops only over explicit lists, never unchecked binary dimensions.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BayesianStackelbergCommitment

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Game := BayesianStackelbergCommitmentInstance
private abbrev Cert := List ℕ × List ℕ

/-! ### The homogeneous system for a fixed response -/

private abbrev Types (i : Game) := Fin i.2.2.1.length
private abbrev Row (i : Game) := Option (Types i × Fin i.2.1)

private def val (z : ℕ × ℕ) : ℤ := (z.1 : ℤ) - z.2

private def payoff (u : List (List (ℕ × ℕ))) (s t : ℕ) : ℤ :=
  val ((u.getD s []).getD t (0, 0))

-- `none` is the threshold row. Each other row compares the chosen action to a deviation.
private def coeff (i : Game) (t : Types i → ℕ) (r : Row i) (s : Fin i.1) : ℤ :=
  match r with
  | none => (i.2.2.2.2.2.2 : ℤ) * (∑ θ : Types i,
      (i.2.2.1.getD θ 0 : ℤ) * payoff i.2.2.2.1 s (t θ)) -
      (i.2.2.1.sum : ℤ) * val i.2.2.2.2.2.1
  | some (θ, j) => payoff (i.2.2.2.2.1.getD θ []) s (t θ) -
      payoff (i.2.2.2.2.1.getD θ []) s j

private def meets (i : Game) (t : Types i → ℕ) (p : Fin i.1 → ℝ) : Prop :=
  ∀ r, 0 ≤ ∑ s, p s * (coeff i t r s : ℝ)

private theorem meets_iff {i : Game} (hw : WellFormed i) (t : Types i → Fin i.2.1)
    (p : Fin i.1 → ℝ) (hp : ∑ s, p s = 1) :
    meets i (fun θ => (t θ).val) p ↔
      (∀ θ j, ∑ s, p s * followerUtility i θ s j ≤
        ∑ s, p s * followerUtility i θ s (t θ)) ∧
      threshold i ≤ ∑ θ, prior i θ * ∑ s, p s * leaderUtility i s (t θ) := by
  rw [meets, Option.forall, Prod.forall, and_comm]
  apply and_congr
  · simp only [coeff, payoff, val, Int.cast_sub, Int.cast_natCast, mul_sub,
      Finset.sum_sub_distrib, sub_nonneg, followerUtility, intVal]
  · have hw' : (0 : ℝ) < i.2.2.1.sum := by exact_mod_cast hw.2.2.1
    have hd : (0 : ℝ) < i.2.2.2.2.2.2 := by exact_mod_cast hw.2.2.2.2.2.2
    let w := fun θ : Types i => (i.2.2.1.getD θ 0 : ℝ)
    let u := fun s θ => leaderUtility i s (t θ)
    let b := intVal i.2.2.2.2.2.1
    let d := (i.2.2.2.2.2.2 : ℝ)
    let W := (i.2.2.1.sum : ℝ)
    have ec (s : Fin i.1) : (coeff i (fun θ => (t θ).val) none s : ℝ) =
        d * (∑ θ, w θ * u s θ) - W * b := by
      simp only [coeff, val, payoff, w, u, b, d, W, leaderUtility, intVal, Int.cast_sub,
        Int.cast_mul, Int.cast_sum, Int.cast_natCast]
    have e : (∑ s, p s * (d * (∑ θ, w θ * u s θ))) =
        (∑ θ, w θ * (∑ s, p s * u s θ)) * d := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [ec, mul_sub, Finset.sum_sub_distrib, e, ← Finset.sum_mul, hp, one_mul,
      sub_nonneg]
    change W * b ≤ _ ↔ b / d ≤ ∑ θ, w θ / W * ∑ s, p s * u s θ
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, mul_comm W b]
    exact (div_le_div_iff₀ hd hw').symm

private def valid (i : Game) (c : Cert) : Prop :=
  WellFormed i ∧ c.1.length = i.1 ∧ 0 < c.1.sum ∧
    (∀ θ : Types i, c.2.getD θ 0 < i.2.1) ∧
    meets i (fun θ => c.2.getD θ 0) (fun s => c.1.getD s 0)

private theorem sum_getD {l : List ℕ} {m : ℕ} (hl : l.length = m) :
    (∑ j : Fin m, (l.getD j 0 : ℝ)) = l.sum := by
  subst m
  have e : (fun j : Fin l.length => l.getD j 0) = l.get := by
    funext j
    exact List.getD_eq_getElem _ _ j.isLt
  rw [← Nat.cast_sum, ← List.sum_ofFn, e, List.ofFn_get]

private theorem sound {i : Game} {c : Cert} (h : valid i c) :
    WellFormed i ∧ BayesianStackelbergCommitmentFeasible i := by
  obtain ⟨hw, hl, hp, ht, hrows⟩ := h
  let t := fun θ : Types i => (⟨c.2.getD θ 0, ht θ⟩ : Fin i.2.1)
  let p := fun s : Fin i.1 => (c.1.getD s 0 : ℝ) / c.1.sum
  have hd : (0 : ℝ) < c.1.sum := by exact_mod_cast hp
  have hsum : ∑ s, p s = 1 := by
    unfold p
    rw [← Finset.sum_div, sum_getD hl, div_self hd.ne']
  refine ⟨hw, p, fun s => div_nonneg (Nat.cast_nonneg _) hd.le, hsum, t,
    (meets_iff hw t p hsum).mp (fun r => ?_)⟩
  simp only [p, div_mul_eq_mul_div, ← Finset.sum_div]
  exact div_nonneg (hrows r) hd.le

private theorem firstRow_length {i : Game} (hw : WellFormed i) :
    (i.2.2.2.1.getD 0 []).length = i.2.1 := by
  obtain ⟨hm, hr⟩ := hw.2.2.2.1
  have h0 : 0 < i.2.2.2.1.length := hm.symm ▸ hw.1
  rw [List.getD_eq_getElem _ _ h0]
  exact hr _ (List.getElem_mem h0)

/-! ### Size on the canonical encoding -/

section Bounds

variable {N : ℕ} {A B : Type} [BitstringEncoding A] [BitstringEncoding B]

-- The spare bit also covers the default pair (0,0), represented by one delimiter.
private def Fits (N : ℕ) (a : A) : Prop := (bitEncode a).length ≤ N + 1

private theorem Fits.fst {p : A × B} (h : Fits N p) : Fits N p.1 :=
  (PolyRaw.length_encode_fst_le p).trans h

private theorem Fits.snd {p : A × B} (h : Fits N p) : Fits N p.2 :=
  (PolyRaw.length_encode_snd_le p).trans h

private theorem Fits.length {l : List A} (h : Fits N l) : l.length ≤ N + 1 :=
  (PolyRaw.length_le_encode_list l).trans h

private theorem Fits.get {l : List A} (h : Fits N l) (j : ℕ) (d : A) (hd : Fits N d) :
    Fits N (l.getD j d) := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact (PolyRaw.length_encode_mem_le (List.getElem_mem hj)).trans h
  · rw [List.getD_eq_default _ _ (le_of_not_gt hj)]
    exact hd

private theorem Fits.nil : Fits N ([] : List A) := Nat.zero_le _

private theorem Fits.nat {a : ℕ} (h : Fits N a) : (a : ℝ) ≤ 2 ^ (N + 2) := by
  rw [Fits, BinaryNatEncoding.length_bitEncode] at h
  exact_mod_cast (Nat.size_le.mp (h.trans (Nat.le_succ _))).le

private theorem Fits.signed {a : ℕ × ℕ} (h : Fits N a) : |(val a : ℝ)| ≤ 2 ^ (N + 2) := by
  simp only [val, Int.cast_sub, Int.cast_natCast]
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (Nat.cast_nonneg _)).trans h.fst.nat,
    (sub_le_self _ (Nat.cast_nonneg _)).trans h.snd.nat⟩

private theorem Fits.payoff {u : List (List (ℕ × ℕ))} (h : Fits N u) (s t : ℕ) :
    |(payoff u s t : ℝ)| ≤ 2 ^ (N + 2) :=
  ((h.get s [] .nil).get t (0, 0) (Nat.succ_le_succ (Nat.zero_le _))).signed

private theorem dims {i : Game} (h : Fits N i) (hw : WellFormed i) :
    i.1 ≤ N + 1 ∧ i.2.1 ≤ N + 1 ∧ i.2.2.1.length ≤ N + 1 := by
  have hl := h.snd.snd.snd.fst
  exact ⟨hw.2.2.2.1.1 ▸ hl.length, firstRow_length hw ▸ (hl.get 0 [] .nil).length,
    h.snd.snd.fst.length⟩

private theorem coeff_bound {i : Game} (h : Fits N i) (t : Types i → ℕ)
    (r : Row i) (s : Fin i.1) : |(coeff i t r s : ℝ)| ≤ 2 ^ (4 * (N + 2) + 1) := by
  let M : ℝ := 2 ^ (N + 2)
  have hm : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hm0 : 0 ≤ M := zero_le_one.trans hm
  have hlen : (i.2.2.1.length : ℝ) ≤ M := by
    unfold M
    exact_mod_cast (h.snd.snd.fst.length.trans (Nat.le_succ _)).trans Nat.lt_two_pow_self.le
  have hw (θ : Types i) : (i.2.2.1.getD θ 0 : ℝ) ≤ M :=
    (h.snd.snd.fst.get θ 0 (Nat.zero_le _)).nat
  have hW : (i.2.2.1.sum : ℝ) ≤ M * M := by
    rw [← sum_getD rfl]
    refine (Finset.sum_le_sum fun θ _ => hw θ).trans ?_
    simpa [Types] using mul_le_mul_of_nonneg_right hlen hm0
  rw [pow_succ, Nat.mul_comm 4, pow_mul, mul_two]
  cases r with
  | some p =>
    have hf := h.snd.snd.snd.snd.fst.get p.1 [] .nil
    have hm4 : M ≤ M ^ 4 := le_self_pow₀ hm (by decide)
    rw [coeff, Int.cast_sub]
    exact (abs_sub _ _).trans (add_le_add ((hf.payoff _ _).trans hm4)
      ((hf.payoff _ _).trans hm4))
  | none =>
    have hl := h.snd.snd.snd.fst
    have ht := h.snd.snd.snd.snd.snd
    simp only [coeff, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hpart : |∑ θ : Types i, (i.2.2.1.getD θ 0 : ℝ) *
          (payoff i.2.2.2.1 s (t θ) : ℝ)| ≤ M * M * M := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simp only [abs_mul, Nat.abs_cast]
        refine (Finset.sum_le_sum (fun θ _ => mul_le_mul_of_nonneg_left
          (hl.payoff s (t θ)) (Nat.cast_nonneg (i.2.2.1.getD θ 0)))).trans ?_
        rw [← Finset.sum_mul, sum_getD rfl]
        exact mul_le_mul_of_nonneg_right hW hm0
      refine (mul_le_mul ht.snd.nat hpart (abs_nonneg _) hm0).trans ?_
      change M * (M * M * M) ≤ M ^ 4
      exact le_of_eq (by ring)
    · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      refine (mul_le_mul hW ht.fst.signed (abs_nonneg _) (mul_nonneg hm0 hm0)).trans ?_
      change M * M * M ≤ M ^ 4
      rw [← sq, ← pow_succ]
      exact pow_le_pow_right₀ hm (by decide)

private noncomputable def certBound : Polynomial ℕ :=
  let n := Polynomial.X + 1
  let r := n * n + 1
  let k := Polynomial.C 4 * (n + 1) + 1
  let width := (r + 1 + (n + r) + Polynomial.C 2 * k) * (n + r) + 1
  Polynomial.C 2 * (n * (Polynomial.C 2 * width + 1)) + 1 + n * (Polynomial.C 2 * n + 1)

private theorem cert_length {i : Game} (hi : Fits N i) (hw : WellFormed i)
    (q : Fin i.1 → ℕ) (t : Types i → Fin i.2.1)
    (hq : ∀ s, (q s).size ≤ (Fintype.card (Row i) + 1 + (i.1 + Fintype.card (Row i)) +
      2 * (4 * (N + 2) + 1)) * (i.1 + Fintype.card (Row i)) + 1) :
    (bitEncode (List.ofFn q, List.ofFn fun θ => (t θ).val)).length ≤ certBound.eval N := by
  obtain ⟨hm, hn, ht⟩ := dims hi hw
  let r := (N + 1) * (N + 1) + 1
  have hr : Fintype.card (Row i) ≤ r := by
    simp only [Row, Types, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, r]
    exact Nat.add_le_add_right (Nat.mul_le_mul ht hn) _
  let width := (r + 1 + (N + 1 + r) + 2 * (4 * (N + 2) + 1)) * (N + 1 + r) + 1
  have hq' : (bitEncode (List.ofFn q)).length ≤ (N + 1) * (2 * width + 1) := by
    refine (list_nat_encode_length_le _ width ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hm))
    intro a ha
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ha
    refine (hq s).trans ?_
    unfold width
    gcongr
  have ht' := bounded_nat_list_encode_length_le (List.ofFn fun θ => (t θ).val) (N + 1)
    (by simpa [Types] using ht) (by
      intro a ha
      obtain ⟨θ, rfl⟩ := List.mem_ofFn.mp ha
      exact (t θ).isLt.trans_le hn)
  change (delimit (bitEncode (List.ofFn q)) ++ bitEncode (List.ofFn fun θ => (t θ).val)).length ≤ _
  simp only [List.length_append, length_delimit, certBound, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hq') _) ht'

private theorem get_ofFn {m : ℕ} (a : Fin m → ℕ) (s : Fin m) :
    (List.ofFn a).getD s 0 = a s := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

private theorem complete {i : Game}
    (hw : WellFormed i) (hf : BayesianStackelbergCommitmentFeasible i) :
    ∃ c : Cert, valid i c ∧ (bitEncode c).length ≤ certBound.eval (bitEncode i).length := by
  obtain ⟨p, hp, hs, t, ht⟩ := hf
  have hi : Fits (bitEncode i).length i := Nat.le_succ _
  have hrows := (meets_iff hw t p hs).mpr ht
  obtain ⟨q, hq, ha, hb⟩ := MathlibExt.Analysis.Convex.LPBasic.exists_small_nat_weights
    _ _ (coeff_bound hi (fun θ => (t θ).val)) p hp hs hrows
  refine ⟨(List.ofFn q, List.ofFn fun θ => (t θ).val), ?_,
    cert_length hi hw q t (by simpa only [Fintype.card_fin] using hb)⟩
  refine ⟨hw, List.length_ofFn, by simpa only [List.sum_ofFn] using hq, ?_, ?_⟩
  · intro θ
    simpa only [get_ofFn] using (t θ).isLt
  · simpa only [meets, get_ofFn] using ha

end Bounds

/-! ### Testing the LP rows on decoded inputs -/

-- Represent each signed coefficient as a difference of naturals. Accumulate the two
-- parts separately so the same operation handles prior weights and leader weights.
private def weighted (w : List ℕ) (f : ℕ → ℕ × ℕ) : ℕ × ℕ :=
  (((List.range w.length).map fun j => w.getD j 0 * (f j).1).sum,
   ((List.range w.length).map fun j => w.getD j 0 * (f j).2).sum)

private theorem val_weighted (w : List ℕ) (f : ℕ → ℕ × ℕ) :
    val (weighted w f) = ∑ j : Fin w.length, (w.getD j 0 : ℤ) * val (f j) := by
  simp only [weighted, val, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    Finset.sum_range, Nat.cast_sum, Nat.cast_mul, mul_sub, Finset.sum_sub_distrib]

private def scaledDiff (a : ℕ) (x : ℕ × ℕ) (b : ℕ) (y : ℕ × ℕ) : ℕ × ℕ :=
  (a * x.1 + b * y.2, a * x.2 + b * y.1)

private theorem val_scaledDiff (a : ℕ) (x : ℕ × ℕ) (b : ℕ) (y : ℕ × ℕ) :
    val (scaledDiff a x b y) = (a : ℤ) * val x - (b : ℤ) * val y := by
  simp only [val, scaledDiff, Nat.cast_add, Nat.cast_mul]
  ring

private def checkRow (w : List ℕ) (f : ℕ → ℕ × ℕ) : Bool :=
  decide ((weighted w f).2 ≤ (weighted w f).1)

private theorem checkRow_iff {w : List ℕ} {m : ℕ} (hl : w.length = m) (f : ℕ → ℕ × ℕ) :
    checkRow w f = true ↔ 0 ≤ ∑ s : Fin m, (w.getD s 0 : ℝ) * (val (f s) : ℝ) := by
  subst m
  have h : checkRow w f = true ↔ 0 ≤ (val (weighted w f) : ℝ) := by
    simp [checkRow, val]
  simp only [h, val_weighted, Int.cast_sum, Int.cast_mul, Int.cast_natCast]

-- Use the first leader row, rather than the binary action count, to enumerate deviations.
private def check (i : Game) (c : Cert) : Bool :=
  letI : Decidable (WellFormed i) := by unfold WellFormed; infer_instance
  let types := List.range i.2.2.1.length
  let actions := List.range (i.2.2.2.1.getD 0 []).length
  decide (WellFormed i ∧ c.1.length = i.1 ∧ 0 < c.1.sum) &&
    (types.all (fun θ => decide (c.2.getD θ 0 < i.2.1)) &&
      (checkRow c.1 (fun s => scaledDiff i.2.2.2.2.2.2
        (weighted i.2.2.1 fun θ => (i.2.2.2.1.getD s []).getD (c.2.getD θ 0) (0, 0))
        i.2.2.1.sum i.2.2.2.2.2.1) &&
      types.all fun θ => actions.all fun j => checkRow c.1 fun s =>
        let row := (i.2.2.2.2.1.getD θ []).getD s []
        scaledDiff 1 (row.getD (c.2.getD θ 0) (0, 0)) 1 (row.getD j (0, 0))))

private theorem check_iff (i : Game) (c : Cert) : check i c = true ↔ valid i c := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    and_assoc, valid]
  refine and_congr_right fun hw => and_congr_right fun hl => ?_
  simp only [firstRow_length hw, checkRow_iff hl, val_scaledDiff, val_weighted, Nat.cast_one,
    one_mul, meets, Option.forall, Prod.forall, Types, Fin.forall_iff, coeff, payoff]

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw (fun z : Game × Cert => check z.1 z.2) := by
  unfold check WellFormed
  simp only [↓Bool.decide_and, ↓List.decide_forall_mem, checkRow, weighted, scaledDiff]
  fun_prop

/-- **The threshold decision version of OPTIMAL MIXED STRATEGY TO COMMIT TO in two-player Bayesian
games belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time: one linear program per guessed pure follower strategy, adapted from Conitzer and
Sandholm (2006), Theorems 2 and 8 (see the module docstring). -/
public theorem bayesianStackelbergCommitment_mem_NP :
    bayesianStackelbergCommitmentDec ∈ Cslib.Complexity.NP := by
  have hpair := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have htab := polyCanonical_list (polyCanonical_list hpair)
  have hl := polyCanonical_list polyCanonical_nat
  have hgame : PolyCanonical Game := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hl (polyCanonical_prod htab
      (polyCanonical_prod (polyCanonical_list htab) (polyCanonical_prod hpair polyCanonical_nat)))))
  have dpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have dtab := polyDecodable_list (polyDecodable_list dpair)
  have dl := polyDecodable_list polyDecodable_nat
  have dgame : PolyDecodable Game := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod dl (polyDecodable_prod dtab
      (polyDecodable_prod (polyDecodable_list dtab) (polyDecodable_prod dpair polyDecodable_nat)))))
  refine mem_NP_of_polyRaw hgame dgame (polyCanonical_prod hl hl) (polyDecodable_prod dl dl)
    (P := fun i => WellFormed i ∧ BayesianStackelbergCommitmentFeasible i) ?_ polyCheck
    (fun i c h => sound ((check_iff i c).mp h)) certBound ?_
  · intro x
    unfold bayesianStackelbergCommitmentDec
    cases bitDecode (α := Game) x <;> simp
  · rintro i ⟨hw, hf⟩
    obtain ⟨c, hc, hl⟩ := complete hw hf
    exact ⟨c, (check_iff i c).mpr hc, hl⟩

end MetaMathlibExt.Complexity.NPComplete.BayesianStackelbergCommitment
