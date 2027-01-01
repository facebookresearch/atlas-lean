/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinFeaturesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests

/-!
# MIN-FEATURES belongs to NP

A certificate for an instance `(f, X, n)` is a list `L` of input features. The check
`check i L` asks that the instance is well formed, that `n ≤ f`, that `L` has at most `n`
entries, each below `f`, and that any two examples of `X` that agree on every feature of `L` have
the same target value. `L` may list fewer than `n` features, so that an instance with no examples,
whose numbers `f` and `n` need not be small, passes the empty certificate when `n ≤ f`.

* `check_sound`: a passing certificate gives a well-formed instance with a sufficient set of
  exactly `n` features, the features of `L` enlarged inside `{0, …, f - 1}`.
* `check_complete`: a well-formed instance with a sufficient set `S` of exactly `n` features
  passes `certificateOf i S`, the list of the features of `S`, or the empty list when there are
  no examples. That certificate has at most `|x| (2 |x| + 1)` bits on an encoding `x`
  (`length_certificateOf_le`): with an example, `n ≤ f ≤ |x|`, since every example has `f`
  feature values.
* `checkPoly`: polynomial-time tests on decoded lists compare the feature values, using `false`
  for a missing entry just as in `agree`.
* `minFeatures_mem_NP`: MIN-FEATURES belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinFeatures

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open DecodedInputTests
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- Two examples `x` and `y` agree on every feature of `L`, a feature value missing from an
example's vector counting as false. -/
private def agree (L : List ℕ) (x y : List Bool × Bool) : Bool :=
  L.all fun j => x.1.getD j false == y.1.getD j false

/-- The check of a certificate `L` against a decoded instance `(f, X, n)`. -/
private def check (i : MinFeaturesInstance) (L : List ℕ) : Bool :=
  i.2.1.all (fun x => decide (x.1.length = i.1)) && !decide (i.1 < i.2.2) &&
    !decide (i.2.2 < L.length) && L.all (fun j => decide (j < i.1)) &&
    i.2.1.all fun x => i.2.1.all fun y => !agree L x y || x.2 == y.2

/-- **Soundness.** A passing certificate gives a well-formed instance with a sufficient set of
exactly `n` features. -/
private theorem check_sound {i : MinFeaturesInstance} {L : List ℕ} (h : check i L = true) :
    WellFormed i ∧ MinFeaturesFeasible i := by
  classical
  obtain ⟨f, X, n⟩ := i
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, not_lt] at h
  obtain ⟨⟨⟨⟨hwf, hnf⟩, hLn⟩, hLf⟩, hX⟩ := h
  refine ⟨hwf, ?_⟩
  -- The features of `L`, enlarged to exactly `n` features.
  let T : Finset (Fin f) := Finset.univ.filter fun k => (k : ℕ) ∈ L
  have hT : T.card ≤ n := by
    have hTL : T.card ≤ L.toFinset.card :=
      Finset.card_le_card_of_injOn Fin.val (fun k hk => by simpa [T] using hk)
        (fun a _ b _ hab => Fin.ext hab)
    have := List.toFinset_card_le L
    omega
  obtain ⟨S, hTS, hS⟩ := Finset.exists_superset_card_eq hT (by simpa using hnf)
  refine ⟨S, hS, fun x hx y hy hxy => ?_⟩
  have hag : agree L x y = true := by
    simp only [agree, List.all_eq_true, beq_iff_eq]
    exact fun j hj => hxy ⟨j, hLf j hj⟩ (hTS (by simp [T, hj]))
  rcases hX x hx y hy with h | h
  · rw [hag] at h
    contradiction
  · exact h

/-- The certificate of a set `S` of input features: its features, or the empty list when there
are no examples. -/
private noncomputable def certificateOf (i : MinFeaturesInstance) (S : Finset (Fin i.1)) :
    List ℕ :=
  if i.2.1 = [] then [] else S.toList.map Fin.val

/-- **Completeness.** A well-formed instance with a sufficient set `S` of exactly `n` features
passes the certificate of `S`. -/
private theorem check_complete {i : MinFeaturesInstance} (hw : WellFormed i)
    {S : Finset (Fin i.1)} (hS : S.card = i.2.2)
    (hsuff : ∀ x ∈ i.2.1, ∀ y ∈ i.2.1,
      (∀ j ∈ S, x.1.getD j false = y.1.getD j false) → x.2 = y.2) :
    check i (certificateOf i S) = true := by
  have hnf : i.2.2 ≤ i.1 := hS ▸ card_finset_fin_le S
  unfold certificateOf
  split_ifs with hX
  · simp [check, hX, hnf]
  · simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, not_lt]
    refine ⟨⟨⟨⟨hw, hnf⟩, by simp [hS]⟩, fun j hj => ?_⟩, fun x hx y hy => ?_⟩
    · simp only [List.mem_map, Finset.mem_toList] at hj
      obtain ⟨k, -, rfl⟩ := hj
      exact k.isLt
    · cases hag : agree (S.toList.map Fin.val) x y
      · exact Or.inl rfl
      · refine Or.inr (hsuff x hx y hy fun k hk => ?_)
        simp only [agree, List.all_eq_true, beq_iff_eq] at hag
        exact hag k (List.mem_map_of_mem (Finset.mem_toList.mpr hk))

/-! ### Polynomial-time check -/

private theorem checkPoly :
    Checks (fun z : MinFeaturesInstance × List ℕ => check z.1 z.2 = true) := by
  have eqBits {A : Type} [enc : BitstringEncoding A] {f g : A → Bool}
      (hf : Reads f) (hg : Reads g) : Checks (fun x => f x = g x) := by
    obtain ⟨_, hF, eF⟩ := hf
    obtain ⟨_, hG, eG⟩ := hg
    refine ⟨_, combine (fun a b => a == b) (polyHead hF) (polyHead hG), fun h => ?_⟩
    simp only [bool_eq_of_decode (eF h), bool_eq_of_decode (eG h), List.headD_cons, beq_iff_eq]
  have h : Reads (fun z : MinFeaturesInstance × List ℕ => z) := Reads.self
  have rows := h.fst.snd.fst
  have features := h.snd
  simp only [check, agree, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, not_lt]
  apply Checks.and
  · apply Checks.and
    · apply Checks.and _ (Checks.lengthLe features h.fst.snd.snd)
      apply Checks.and _ (Decoded.Reads.le h.fst.snd.snd h.fst.fst)
      apply Checks.all rows
      exact Checks.lengthEq Reads.self.snd.fst h.fst.fst.lift
    · apply Checks.all features
      exact Checks.lt Reads.self.snd h.fst.fst.lift
  · apply Checks.all rows
    apply Checks.all rows.lift
    apply Checks.or _ (eqBits Reads.self.fst.snd.snd Reads.self.snd.snd)
    apply Checks.not
    apply Checks.all features.lift.lift
    exact eqBits (Decoded.source.left.left.right.left.getD Decoded.source.right false)
      (Decoded.source.left.right.left.getD Decoded.source.right false)

/-! ### The certificate is short -/

/-- An example of a decoded instance has at most as many feature values as the encoding has
bits. -/
private theorem length_le_of_mem {x : List Bool} {i : MinFeaturesInstance}
    (hx : bitDecode x = some i) {e : List Bool × Bool} (he : e ∈ i.2.1) :
    e.1.length ≤ x.length := by
  obtain ⟨f, X, n⟩ := i
  obtain ⟨Fp, r, rfl, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Xp, Np, rfl, hXp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  have hsum := sum_le_of_decode (fun e : List Bool × Bool => e.1.length)
    (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hb) hXp
  have hmem := List.le_sum_of_mem
    (List.mem_map_of_mem (f := fun e : List Bool × Bool => e.1.length) (show e ∈ X from he))
  simp only [List.length_append, length_delimit]
  omega

/-- **The certificate is short.** The certificate of a set of exactly `n` features of a
well-formed instance is at most `|x| (2 |x| + 1)` bits long on an encoding `x`. -/
private theorem length_certificateOf_le {x : List Bool} {i : MinFeaturesInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {S : Finset (Fin i.1)}
    (hS : S.card = i.2.2) :
    (bitEncode (certificateOf i S)).length ≤ x.length * (2 * x.length + 1) := by
  unfold certificateOf
  split_ifs with hX
  · exact Nat.zero_le _
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hX
    have hf : i.1 ≤ x.length := hw e he ▸ length_le_of_mem hx he
    have hb := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le
      (S.toList.map Fin.val) i.1 (by simpa [hS] using card_finset_fin_le S) (by simp)
    exact hb.trans (Nat.mul_le_mul hf (by omega))

/-- **MIN-FEATURES belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem minFeatures_mem_NP :
    minFeaturesDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hrow := polyDecodable_prod (polyDecodable_list polyDecodable_bool) polyDecodable_bool
  have hi : PolyDecodable MinFeaturesInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hrow) hn)
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ MinFeaturesFeasible i)
    (check := fun i L => check i L = true) hi (polyDecodable_list hn)
    (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) (fun x => ?_) checkPoly
    (fun _ _ => check_sound) ?_
  · cases hx : bitDecode (α := MinFeaturesInstance) x <;> simp [minFeaturesDec, hx]
  · rintro x i hx ⟨hw, S, hS, hsuff⟩
    exact ⟨_, check_complete hw hS hsuff, by simpa using length_certificateOf_le hx hw hS⟩

end MetaMathlibExt.Complexity.NPComplete.MinFeatures
