/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.ReedMullerMajorityLogic
public import CSLibExt.Coding.ReedMuller
public import CSLibExt.Computability.Decidability.RAMMachines
public import Mathlib.Algebra.Field.ZMod
import CSLibExt.Coding.BinaryReedMullerParameters
import Mathlib.Combinatorics.Colex
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Convert
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! # Binary Reed–Muller majority-logic decoding

For `r < m`, the order-`r` binary Reed–Muller code has distance `2^(m-r)`, and majority-logic
decoding recovers the coefficients from fewer than half that many errors. A single RAM program
computes the decoder on every received word in quadratic time in the block length.

## References

* [V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*
  (§13.2, Algorithm 13.2.1, Lemma 13.2.5 and Theorem 13.2.6, pp. 279–280)][guruswami2025coding]
-/

public section

attribute [local simp] Cslib.Decidability.ramResolve Cslib.Decidability.ramDestIndex

namespace Cslib.CodingTheory.ReedMuller

open Finset
private abbrev Cube (m : ℕ) := Finset (Fin m)
private abbrev Bits (m : ℕ) := Cube m → ZMod 2
private abbrev ev {m : ℕ} (b : Bits m) (X : Cube m) := ∑ T ∈ X.powerset, b T

private lemma face_eval {m : ℕ} (b : Bits m) (S U : Cube m) (hU : Disjoint S U)
    (hb : ∀ T, S.card < T.card → b T = 0) : ∑ V ∈ S.powerset, ev b (V ∪ U) = b S := by
  classical
  have eval_eq (X : Cube m) : ev b X = ∑ T : Cube m, if T ⊆ X then b T else 0 := by
    have h : (univ.filter fun T : Cube m ↦ T ⊆ X) = X.powerset := by ext T; simp
    rw [← sum_filter, h]
  simp_rw [eval_eq]
  rw [sum_comm]
  have term (T : Cube m) : (∑ V ∈ S.powerset, if T ⊆ V ∪ U then b T else 0) =
      if T = S then b T else 0 := by
    by_cases ht : T.card ≤ S.card
    · exact monomial_face S U T hU ht (b T)
    · simp [hb T (lt_of_not_ge ht)]
  simp_rw [term]
  simp

private abbrev parity {m : ℕ} (f : Bits m) (S U : Cube m) := ∑ V ∈ S.powerset, f (V ∪ U)

private lemma count_bad_faces {m : ℕ} (f g : Bits m) (S : Cube m) (z : ZMod 2)
    (hg : ∀ U ∈ Sᶜ.powerset, parity g S U = z) :
    (Sᶜ.powerset.filter fun U ↦ parity f S U ≠ z).card ≤ hammingDist f g := by
  apply card_le_card_of_surjOn (f := fun X ↦ X \ S)
  intro U hU
  obtain ⟨hU, hbad⟩ := mem_filter.mp hU
  have hex : ∃ V ∈ S.powerset, f (V ∪ U) ≠ g (V ∪ U) := by
    by_contra! he
    exact hbad ((sum_congr rfl he).trans (hg U hU))
  obtain ⟨V, hV, hv⟩ := hex
  refine ⟨V ∪ U, mem_filter.mpr ⟨mem_univ _, hv⟩, ?_⟩
  have hvs := mem_powerset.mp hV
  have hus := mem_powerset.mp hU
  ext i
  simp
  grind [Finset.mem_compl]

private abbrev vote {m : ℕ} (f : Bits m) (S : Cube m) : ZMod 2 :=
  if Sᶜ.powerset.card < 2 * (Sᶜ.powerset.filter fun U ↦ parity f S U = 1).card then 1 else 0

private lemma vote_eq {m : ℕ} (f g : Bits m) (S : Cube m) (z : ZMod 2)
    (hg : ∀ U ∈ Sᶜ.powerset, parity g S U = z)
    (h : 2 * hammingDist f g < Sᶜ.powerset.card) : vote f S = z := by
  have hbad := count_bad_faces f g S z hg
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) z with rfl | rfl
  · have hone : (Sᶜ.powerset.filter fun U ↦ parity f S U = 1) ⊆
        Sᶜ.powerset.filter fun U ↦ parity f S U ≠ 0 := by
      intro U hU
      obtain ⟨hU, hp⟩ := mem_filter.mp hU
      exact mem_filter.mpr ⟨hU, hp ▸ one_ne_zero⟩
    have hle := card_le_card hone
    exact ite_eq_right (by omega)
  · have hsum := card_filter_add_card_filter_not (s := Sᶜ.powerset) (fun U ↦ parity f S U = 1)
    unfold vote
    apply ite_eq_left
    exact (show ∀ a b n e : ℕ, a + b = n → b ≤ e → 2 * e < n → n < 2 * a by omega)
      _ _ _ _ hsum hbad h

private abbrev high {m : ℕ} (b : Bits m) (k : ℕ) : Bits m :=
  fun T ↦ if k ≤ T.card then b T else 0

private abbrev layer {m : ℕ} (w a : Bits m) (k : ℕ) : Bits m :=
  fun S ↦ if S.card = k then vote (fun X ↦ w X - ev a X) S else a S

private lemma recover_layer {m r k : ℕ} (hk : k ≤ r) (w b : Bits m)
    (hr : 2 * hammingDist w (ev b) < 2 ^ (m - r)) :
    layer w (high b (k + 1)) k = high b k := by
  funext S
  by_cases he : S.card = k
  · simp only [layer, he, ↓reduceIte, high, le_refl]
    let a := high b (k + 1)
    let c : Bits m := fun T ↦ b T - a T
    have hc (T : Cube m) (ht : k < T.card) : c T = 0 := by simp [c, a, high, ht]
    have hd : hammingDist (fun X ↦ w X - ev a X) (ev c) = hammingDist w (ev b) := by
      simp [hammingDist, ev, c, sum_sub_distrib]
    apply vote_eq (g := ev c)
    · intro U hU
      have hU' := mem_powerset.mp hU
      have hdis := disjoint_left.mpr (fun i hi hj ↦ (mem_compl.mp (hU' hj)) hi)
      rw [parity, face_eval c S U hdis (he ▸ hc)]
      simp [c, a, high, he]
    · rw [hd, card_powerset, card_compl, Fintype.card_fin, he]
      exact hr.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hk m))
  · simp only [layer, ite_eq_right he, high]
    have hiff : k + 1 ≤ S.card ↔ k ≤ S.card := by omega
    simp [hiff]

private lemma recover_coefficients {m r : ℕ} (w b : Bits m)
    (hb : ∀ S, r < S.card → b S = 0) (hr : 2 * hammingDist w (ev b) < 2 ^ (m - r)) :
    majorityLogicDecode r w = b := by
  have run (k : ℕ) (hk : k ≤ r + 1) :
      (List.range k).reverse.foldl (layer w) (high b k) = b := by
    induction k with
    | zero =>
      change high b 0 = b
      funext S
      simp [high]
    | succ k ih =>
      simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, List.foldl_cons]
      rw [recover_layer (by omega : k ≤ r) w b hr]
      exact ih (by omega)
  have hz : high b (r + 1) = fun _ ↦ 0 := by
    funext S
    simp only [high]
    split_ifs with h
    · exact hb S h
    · rfl
  unfold majorityLogicDecode
  have hh := run (r + 1) le_rfl
  rw [hz] at hh
  exact hh

end Cslib.CodingTheory.ReedMuller

namespace Cslib.CodingTheory.ReedMuller
open Finset
private abbrev supp (x : ℕ) := x.bitIndices.toFinset
private abbrev pack (S : Finset ℕ) : ℕ := ∑ i ∈ S, 2 ^ i
private def proj (s x : ℕ) := pack (supp x \ supp s)

private lemma high_bit {k x : ℕ} (hx : x < 2 ^ k) : supp (2 ^ k + x) = insert k (supp x) := by
  have hk : k ∉ supp x := by simp [supp, Nat.testBit_lt_two_pow hx]
  have h : pack (insert k (supp x)) = 2 ^ k + x := by simp [pack, hk, supp]
  rw [← h]
  exact toFinset_bitIndices_sum_two_pow _

private lemma proj_high {k s x : ℕ} (hx : x < 2 ^ k) :
    proj s (2 ^ k + x) = proj s x + if s.testBit k then 0 else 2 ^ k := by
  unfold proj
  rw [high_bit hx]
  by_cases hk : k ∈ supp s
  · have h : insert k (supp x) \ supp s = supp x \ supp s := by
      ext i
      simp only [mem_sdiff, mem_insert]
      grind only
    have hb : s.testBit k = true := by simpa [supp] using hk
    simp [h, hb]
  · have h : insert k (supp x) \ supp s = insert k (supp x \ supp s) := by
      ext i
      simp only [mem_sdiff, mem_insert]
      grind only
    have hb : s.testBit k = false := by simpa [supp] using hk
    have hx' : k ∉ supp x := by simp [supp, Nat.testBit_lt_two_pow hx]
    rw [h]
    simp [pack, hx', hb, add_comm]

private lemma proj_add_shared (s x : ℕ) : proj s x + pack (supp x ∩ supp s) = x := by
  have h := Finset.sum_sdiff (f :=
      fun i : ℕ ↦ 2 ^ i) (inter_subset_left (s₁ := supp x) (s₂ := supp s))
  have he : supp x \ (supp x ∩ supp s) = supp x \ supp s := by
    ext i
    simp only [mem_sdiff, mem_inter]
    tauto
  simpa only [proj, pack, he, sum_toFinset_bitIndices_two_pow] using h

private lemma proj_le (s x : ℕ) : proj s x ≤ x := by have := proj_add_shared s x; omega

private lemma covers (s x : ℕ) : s ≤ x - proj s x ↔ supp s ⊆ supp x := by
  have h := proj_add_shared s x
  have he : x - proj s x = pack (supp x ∩ supp s) := by omega
  rw [he]
  have hle : pack (supp x ∩ supp s) ≤ s := by
    exact (sum_le_sum_of_subset (f := fun i : ℕ ↦ 2 ^ i) inter_subset_right).trans_eq
      (sum_toFinset_bitIndices_two_pow s)
  constructor
  · intro h'
    have he' := congrArg supp (le_antisymm hle h')
    simpa only [supp, pack, toFinset_bitIndices_sum_two_pow, inter_eq_right] using he'
  · intro h'
    rw [inter_eq_right.mpr h']
    exact (sum_toFinset_bitIndices_two_pow s).ge

private lemma mask_count (m r : ℕ) :
    ∑ k ∈ range (r + 1), ((range (2 ^ m)).filter fun j ↦ (supp j).card = k).card ≤ 2 ^ m := by
  rw [sum_card_fiberwise_eq_card_filter (range (2 ^ m)) (range (r + 1)) (fun j ↦ (supp j).card)]
  exact (card_filter_le ..).trans_eq (card_range _)

private def maskOf (m j : ℕ) : Finset (Fin m) := univ.filter fun i ↦ j.testBit i.val

private lemma map_maskOf {m j : ℕ} (hj : j < 2 ^ m) :
    (maskOf m j).map Fin.valEmbedding = supp j := by
  ext i
  simp only [mem_map, maskOf, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply,
    supp, List.mem_toFinset, Nat.mem_bitIndices]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro h
    have hi : i < m := by
      by_contra! h'
      exact (Nat.not_le_of_lt hj) ((Nat.pow_le_pow_right (by decide) h').trans
        (Nat.ge_two_pow_of_testBit h))
    exact ⟨⟨i, hi⟩, h, rfl⟩

private noncomputable def maskEquiv (m : ℕ) : Fin (2 ^ m) ≃ Finset (Fin m) :=
  Equiv.ofBijective (fun j ↦ maskOf m j) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro x y e
    have h := congrArg (Finset.map Fin.valEmbedding) e
    simp only [map_maskOf x.isLt, map_maskOf y.isLt] at h
    apply Fin.ext
    simpa only [supp, pack, sum_toFinset_bitIndices_two_pow] using congrArg pack h, by simp⟩)

private lemma mask_proj {m s x : ℕ} (hs : s < 2 ^ m) (hx : x < 2 ^ m) :
    maskOf m (proj s x) = maskOf m x \ maskOf m s := by
  apply Finset.map_injective Fin.valEmbedding
  rw [map_maskOf ((proj_le s x).trans_lt hx), Finset.map_sdiff, map_maskOf hx, map_maskOf hs]
  exact toFinset_bitIndices_sum_two_pow _

private lemma face_bucket {m : ℕ} (S U : Finset (Fin m)) (hU : Disjoint S U)
    (f : Finset (Fin m) → ZMod 2) :
    (∑ X : Finset (Fin m), if X \ S = U then f X else 0) =
      ∑ V ∈ S.powerset, f (V ∪ U) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun V _ ↦ V ∪ U)
  · intro V hV
    have hs := mem_powerset.mp hV
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    ext i
    simp only [mem_sdiff, mem_union]
    grind [Finset.disjoint_left]
  · intro V hV W hW e
    have hs := mem_powerset.mp hV
    have ht := mem_powerset.mp hW
    ext i
    have := Finset.ext_iff.mp e i
    simp only [mem_union] at this
    grind [Finset.disjoint_left]
  · intro X hX
    obtain ⟨_, rfl⟩ := mem_filter.mp hX
    refine ⟨X ∩ S, mem_powerset.mpr inter_subset_right, ?_⟩
    ext i
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  · simp

private lemma bucket_by_index {m : ℕ} (s u : Fin (2 ^ m))
    (hu : Disjoint (maskOf m s) (maskOf m u)) (f : Finset (Fin m) → ZMod 2) :
    (∑ j : Fin (2 ^ m), if proj s j = u then f (maskOf m j) else 0) =
      ∑ V ∈ (maskOf m s).powerset, f (V ∪ maskOf m u) := by
  have hp (j : Fin (2 ^ m)) : proj s j = u ↔ maskOf m j \ maskOf m s = maskOf m u := by
    rw [← mask_proj s.isLt j.isLt]
    let q : Fin (2 ^ m) := ⟨proj s j, (proj_le s j).trans_lt j.isLt⟩
    change q.val = u.val ↔ (maskEquiv m) q = (maskEquiv m) u
    exact Fin.val_inj.trans (maskEquiv m).injective.eq_iff.symm
  simp_rw [hp]
  rw [← face_bucket _ _ hu]
  exact (maskEquiv m).sum_comp (fun X ↦ if X \ maskOf m s = maskOf m u then f X else 0)

private lemma operation_bound (m r A B : ℕ) (hr : r < m) :
    let n := 2 ^ m
    (∑ k ∈ range (r + 1), (A * n + B * n *
      ((range n).filter fun j ↦ (supp j).card = k).card)) ≤ (A + B) * n ^ 2 := by
  dsimp only
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  have hk : r + 1 ≤ 2 ^ m := hr.trans (Nat.lt_two_pow_self (n := m))
  have hb := mask_count m r
  calc
    _ ≤ 2 ^ m * (A * 2 ^ m) + B * 2 ^ m * 2 ^ m := by gcongr; exact_mod_cast hk
    _ = _ := by ring

private def scannedVote {m : ℕ} (s : Fin (2 ^ m)) (f : Finset (Fin m) → ZMod 2) : ZMod 2 :=
  let clean := Finset.univ.filter fun u : Fin (2 ^ m) ↦ u.val ≤ proj s u
  let bucket (u : Fin (2 ^ m)) := ∑ j : Fin (2 ^ m), if proj s j = u then f (maskOf m j) else 0
  if clean.card < 2 * (clean.filter fun u ↦ bucket u = 1).card then 1 else 0

private lemma scannedVote_spec {m : ℕ} (s : Fin (2 ^ m)) (f : Finset (Fin m) → ZMod 2) :
    let S := maskOf m s
    let faces := Sᶜ.powerset
    scannedVote s f = if faces.card < 2 * (faces.filter fun U ↦
      (∑ V ∈ S.powerset, f (V ∪ U)) = 1).card then 1 else 0 := by
  let e := maskEquiv m
  let clean := univ.filter fun u : Fin (2 ^ m) ↦ u.val ≤ proj s u
  have spec (u : Fin (2 ^ m)) : u ∈ clean ↔ maskOf m u ⊆ (maskOf m s)ᶜ := by
    change (_ ∈ univ.filter _) ↔ _
    simp only [mem_filter, mem_univ, true_and]
    let p : Fin (2 ^ m) := ⟨proj s u, (proj_le s u).trans_lt u.isLt⟩
    have he : proj s u = u ↔ maskOf m u \ maskOf m s = maskOf m u := by
      rw [← mask_proj s.isLt u.isLt]
      change p.val = u.val ↔ e p = e u
      exact Fin.val_inj.trans e.injective.eq_iff.symm
    have hl := proj_le s u
    rw [show u.val ≤ proj s u ↔ proj s u = u by omega, he]
    constructor
    · intro hh i hi
      have h := mem_sdiff.mp (hh.symm ▸ hi)
      exact mem_compl.mpr h.2
    · intro hh
      ext i
      simp only [mem_sdiff]
      exact ⟨And.left, fun hi ↦ ⟨hi, mem_compl.mp (hh hi)⟩⟩
  have hm : clean.map e.toEmbedding = (maskOf m s)ᶜ.powerset := by
    ext U
    obtain ⟨u, rfl⟩ := e.surjective U
    simp only [mem_map_equiv, Equiv.symm_apply_apply, mem_powerset]
    exact spec u
  let ones := clean.filter fun u :
      Fin (2 ^ m) ↦ (∑ j : Fin (2 ^ m), if proj s j = u then f (maskOf m j) else 0) = 1
  have ho : ones.map e.toEmbedding = ((maskOf m s)ᶜ.powerset.filter fun U ↦
      (∑ V ∈ (maskOf m s).powerset, f (V ∪ U)) = 1) := by
    ext U
    obtain ⟨u, rfl⟩ := e.surjective U
    simp only [mem_map_equiv, Equiv.symm_apply_apply, ones, mem_filter, mem_powerset]
    change (_ ∧ _) ↔ maskOf m u ⊆ (maskOf m s)ᶜ ∧ _
    rw [spec]
    apply and_congr_right
    intro hu
    have hdis : Disjoint (maskOf m s) (maskOf m u) :=
      disjoint_left.mpr fun i hi hj ↦ (mem_compl.mp (hu hj)) hi
    rw [bucket_by_index s u hdis f]
    rfl
  change (if clean.card < 2 * ones.card then _ else _) = _
  rw [← ho, ← hm]
  simp

end Cslib.CodingTheory.ReedMuller

namespace Cslib.CodingTheory.ReedMuller
open Cslib.Decidability

private inductive Val where
  | get (a : RAMAddr)
  | add (a b : RAMAddr)
  | sub (a b : RAMAddr)

private def Val.code : Val → List RAMInstr
  | .get a => [.load a]
  | .add a b => [.load a, .add b]
  | .sub a b => [.load a, .sub b]

private inductive Cmd where
  | put (d : RAMDest) (v : Val)
  | seq (p q : Cmd)
  | ifZ (v : Val) (yes no : Cmd)
  | whileNZ (v : Val) (body : Cmd)
  | skip

private def Cmd.size : Cmd → ℕ
  | .skip => 0
  | .put _ v => v.code.length + 1
  | .seq p q => p.size + q.size
  | .ifZ v yes no => v.code.length + 1 + no.size + 1 + yes.size
  | .whileNZ v body => v.code.length + 1 + body.size + 1

private def Cmd.compile : Cmd → ℕ → List RAMInstr
  | .skip, _ => []
  | .put d v, _ => v.code ++ [.store d]
  | .seq p q, pc => p.compile pc ++ q.compile (pc + p.size)
  | .ifZ v yes no, pc =>
    let start := pc + v.code.length + 1
    v.code ++ [.jz (start + no.size + 1)] ++ no.compile start ++
      [.jump (start + no.size + 1 + yes.size)] ++ yes.compile (start + no.size + 1)
  | .whileNZ v body, pc =>
    let start := pc + v.code.length + 1
    v.code ++ [.jz (start + body.size + 1)] ++ body.compile start ++ [.jump pc]

private lemma Cmd.length_compile (p : Cmd) (pc : ℕ) : (p.compile pc).length = p.size := by
  induction p generalizing pc <;> simp [compile, size, *, Nat.add_assoc] <;> omega

private abbrev Registers := ℕ → ℕ
private def operand (s : Registers) : RAMAddr → ℕ := ramResolve ⟨0, 0, s⟩
private def dst (s : Registers) : RAMDest → ℕ := ramDestIndex ⟨0, 0, s⟩
private def Val.eval (s : Registers) : Val → ℕ
  | .get a => operand s a
  | .add a b => operand s a + operand s b
  | .sub a b => operand s a - operand s b

private inductive Runs : Cmd → Registers → Registers → ℕ → Prop where
  | skip {s} : Runs .skip s s 0
  | put {s d v} : Runs (.put d v) s (Function.update s (dst s d) (v.eval s)) (v.code.length + 1)
  | seq {p q s u t a b} : Runs p s u a → Runs q u t b → Runs (.seq p q) s t (a + b)
  | yes {v yes no s t a} : v.eval s = 0 → Runs yes s t a →
      Runs (.ifZ v yes no) s t (v.code.length + 1 + a)
  | no {v yes no s t a} : v.eval s ≠ 0 → Runs no s t a →
      Runs (.ifZ v yes no) s t (v.code.length + 1 + a + 1)
  | stop {v body s} : v.eval s = 0 → Runs (.whileNZ v body) s s (v.code.length + 1)
  | again {v body s u t a b} : v.eval s ≠ 0 → Runs body s u a → Runs (.whileNZ v body) u t b →
      Runs (.whileNZ v body) s t (v.code.length + 1 + a + 1 + b)

private def Located (prog : List RAMInstr) (pc : ℕ) (code : List RAMInstr) : Prop :=
  ∀ i op, code[i]? = some op → prog[pc + i]? = some op

private lemma Located.split {prog pc a b} (h : Located prog pc (a ++ b)) :
    Located prog pc a ∧ Located prog (pc + a.length) b := by
  constructor
  · intro i op hi
    apply h
    have lt : i < a.length := by
      by_contra! hn
      rw [List.getElem?_eq_none_iff.mpr hn] at hi
      contradiction
    rw [List.getElem?_append_left lt]
    exact hi
  · intro i op hi
    rw [Nat.add_assoc]
    apply h
    simpa [List.getElem?_append_right] using hi

private lemma Located.instr {prog pc op} (h : Located prog pc [op]) : prog[pc]? = some op := by
  simpa using h 0 op rfl

private abbrev Travel (p : List RAMInstr) (n : ℕ) (s t : RAMState) := ramExecN p n s = t

private lemma travel_add {p n k s u t} (h : Travel p n s u) (g : Travel p k u t) :
    Travel p (n + k) s t := by
  unfold Travel ramExecN at *
  rw [add_comm n k, Function.iterate_add_apply, h, g]

private lemma Val.travel (v : Val) {prog pc} (h : Located prog pc v.code) (a : ℕ) (s : Registers) :
    Travel prog v.code.length ⟨pc, a, s⟩ ⟨pc + v.code.length, v.eval s, s⟩ := by
  cases v with
  | get r =>
    have hh : prog[pc]? = some (.load r) := h.instr
    change ramStep prog ⟨pc, a, s⟩ = _
    simp [ramStep, hh, code, eval, operand]
  | add r q =>
    have hh : prog[pc]? = some (.load r) := by simpa using h 0 _ rfl
    have hj : prog[pc + 1]? = some (.add q) := h 1 _ rfl
    change ramStep prog (ramStep prog ⟨pc, a, s⟩) = _
    simp [ramStep, hh, hj, code, eval, operand]
  | sub r q =>
    have hh : prog[pc]? = some (.load r) := by simpa using h 0 _ rfl
    have hj : prog[pc + 1]? = some (.sub q) := h 1 _ rfl
    change ramStep prog (ramStep prog ⟨pc, a, s⟩) = _
    simp [ramStep, hh, hj, code, eval, operand]

private lemma Located.cons {prog pc i rest} (h : Located prog pc (i :: rest)) :
    prog[pc]? = some i ∧ Located prog (pc + 1) rest := by
  have h' : Located prog pc ([i] ++ rest) := h
  exact ⟨h'.split.1.instr, h'.split.2⟩

private lemma single_jump {p q pc a s} (h : p[pc]? = some (RAMInstr.jump q)) :
    Travel p 1 ⟨pc, a, s⟩ ⟨q, a, s⟩ := by
  change ramStep _ _ = _
  simp [ramStep, h]

private lemma single_jz {p q pc a s} (h : p[pc]? = some (RAMInstr.jz q)) :
    Travel p 1 ⟨pc, a, s⟩ ⟨if a = 0 then q else pc + 1, a, s⟩ := by
  change ramStep _ _ = _
  simp [ramStep, h]

private lemma Located.branch {prog pc v yes no}
    (h : Located prog pc ((Cmd.ifZ v yes no).compile pc)) :
    let i := pc + v.code.length
    let j := i + 1 + no.size
    Located prog pc v.code ∧ prog[i]? = some (.jz (j + 1)) ∧
      Located prog (i + 1) (no.compile (i + 1)) ∧ prog[j]? = some (.jump (j + 1 + yes.size)) ∧
      Located prog (j + 1) (yes.compile (j + 1)) := by
  simp only [Cmd.compile, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hv, ht⟩ := h.split
  obtain ⟨hj, ht⟩ := ht.cons
  obtain ⟨hn, ht⟩ := ht.split
  rw [Cmd.length_compile] at ht
  exact ⟨hv, hj, hn, ht.cons⟩

private lemma Located.loopParts {prog pc v body}
    (h : Located prog pc ((Cmd.whileNZ v body).compile pc)) :
    let i := pc + v.code.length
    let j := i + 1 + body.size
    Located prog pc v.code ∧ prog[i]? = some (.jz (j + 1)) ∧
      Located prog (i + 1) (body.compile (i + 1)) ∧ prog[j]? = some (.jump pc) := by
  simp only [Cmd.compile, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hv, ht⟩ := h.split
  obtain ⟨hj, ht⟩ := ht.cons
  obtain ⟨hb, ht⟩ := ht.split
  rw [Cmd.length_compile] at ht
  exact ⟨hv, hj, hb, ht.instr⟩

private lemma Runs.sound {cmd s t n} (run : Runs cmd s t n) (prog : List RAMInstr)
    (pc acc : ℕ) (loc : Located prog pc (cmd.compile pc)) :
    ∃ b, Travel prog n ⟨pc, acc, s⟩ ⟨pc + cmd.size, b, t⟩ := by
  induction run generalizing pc acc with
  | skip => exact ⟨acc, rfl⟩
  | @put s d v =>
    obtain ⟨hv, hd⟩ := loc.split
    have hh := hd.instr
    refine ⟨v.eval s, travel_add (v.travel hv acc s) ?_⟩
    change ramStep prog _ = _
    simp [ramStep, hh, dst, Cmd.size, Nat.add_assoc]
  | @seq p q s u t a b _ _ ip iq =>
    obtain ⟨hp, hq⟩ := loc.split
    rw [Cmd.length_compile] at hq
    obtain ⟨x, hx⟩ := ip _ acc hp
    obtain ⟨y, hy⟩ := iq _ x hq
    exact ⟨y, by simpa only [Cmd.size, Nat.add_assoc] using travel_add hx hy⟩
  | @yes v yes no s t a hz _ ih =>
    obtain ⟨hv, hj, _, _, hy⟩ := loc.branch
    have hh := single_jz (s := s) (a := v.eval s) hj
    rw [ite_eq_left hz] at hh
    obtain ⟨b, hb⟩ := ih _ (v.eval s) hy
    have done := travel_add (travel_add (v.travel hv acc s) hh) hb
    exact ⟨b, by simpa only [Cmd.size, Nat.add_assoc] using done⟩
  | @no v yes no s t a hn _ ih =>
    obtain ⟨hv, hj, hno, hskip, _⟩ := loc.branch
    have hh := single_jz (s := s) (a := v.eval s) hj
    rw [ite_eq_right hn] at hh
    obtain ⟨b, hb⟩ := ih _ (v.eval s) hno
    have done := travel_add (travel_add (travel_add (v.travel hv acc s) hh) hb) (single_jump hskip)
    exact ⟨b, by simpa only [Cmd.size, Nat.add_assoc] using done⟩
  | @stop v body s hz =>
    obtain ⟨hv, hj, _, _⟩ := loc.loopParts
    have hh := single_jz (s := s) (a := v.eval s) hj
    rw [ite_eq_left hz] at hh
    have done := travel_add (v.travel hv acc s) hh
    exact ⟨v.eval s, by simpa only [Cmd.size, Nat.add_assoc] using done⟩
  | @again v body s u t a b hn _ _ ib iw =>
    obtain ⟨hv, hj, hbody, hback⟩ := loc.loopParts
    have hh := single_jz (s := s) (a := v.eval s) hj
    rw [ite_eq_right hn] at hh
    obtain ⟨x, hx⟩ := ib _ (v.eval s) hbody
    obtain ⟨y, hy⟩ := iw pc x loc
    exact ⟨y, travel_add (travel_add (travel_add (travel_add (v.travel hv acc s) hh) hx)
      (single_jump hback)) hy⟩

private def block (l : List Cmd) := l.foldr Cmd.seq .skip
private abbrev reg := RAMAddr.dir
private abbrev imm := RAMAddr.imm
private abbrev dp := RAMAddr.ind
private abbrev val := Val.get
private def setR (i : ℕ) (v : Val) := Cmd.put (.dir i) v
private def copyR (i : ℕ) (a : RAMAddr) := setR i (val a)
private def incR (i : ℕ) := setR i (.add (reg i) (imm 1))
private def decR (i : ℕ) := setR i (.sub (reg i) (imm 1))
private def twiceR (i : ℕ) := setR i (.add (reg i) (reg i))

-- Registers 28 and 29 are reserved for computing array addresses.
private def readR (d base idx : ℕ) := block [setR 28 (.add (reg base) (reg idx)), copyR d (dp 28)]
private def writeR (base idx : ℕ) (a : RAMAddr) := block [setR 29 (.add (reg base) (reg idx)),
  .put (.ind 29) (val a)]
private def flipR (base idx : ℕ) := block [setR 29 (.add (reg base) (reg idx)),
  .put (.ind 29) (.sub (imm 1) (dp 29))]
private def loopR (i bound : ℕ) (body : Cmd) := Cmd.seq (copyR i (imm 0))
  (.whileNZ (.sub (reg bound) (reg i)) (.seq body (incR i)))

-- Preserve the first two received bits in the branch taken while moving the input right.
private def sizeLoop := Cmd.whileNZ (val (reg 3)) (block [twiceR 2, decR 3])
private def sizeHead := block [copyR 2 (imm 1), copyR 3 (reg 0)]
private def computeSize := Cmd.seq sizeHead sizeLoop
private def indexDownBody :=
    block [setR 3 (.add (reg 2) (imm 62)), .put (.ind 3) (val (dp 2)), decR 2]
private def indexDown := Cmd.whileNZ (.sub (reg 2) (imm 3)) indexDownBody
private def moveInput (u v : ℕ) := Cmd.seq computeSize (.seq (incR 2) (.seq indexDown
  (block [copyR 64 (imm u), copyR 65 (imm v)])))

private def relocate := Cmd.ifZ (val (reg 2))
  (.ifZ (val (reg 3)) (moveInput 0 0) (moveInput 0 1))
  (.ifZ (val (reg 3)) (moveInput 1 0) (moveInput 1 1))

-- Register 2 holds n; registers 3..9 hold the bases of the current residual,
-- next residual, projection, parity buckets, halves, cardinalities and coefficients.
private def placeBanks := block [copyR 3 (imm 64),
  block ((List.range 6).map fun i ↦ setR (4 + i) (.add (reg (3 + i)) (reg 2))),
  copyR 12 (imm 0), copyR 19 (imm 0)]
private def splitPair := block [readR 20 8 19,
  writeR 7 12 (reg 19), writeR 8 12 (reg 20), incR 12, incR 20,
  writeR 7 12 (reg 19), writeR 8 12 (reg 20), incR 12, incR 19]
private def fillPairs := Cmd.whileNZ (.sub (reg 2) (reg 12)) splitPair
private def copyBank (src dest : ℕ) := loopR 12 2 (block [readR 20 src 12, writeR dest 12 (reg 20)])
private def initTables := Cmd.seq computeSize (.seq placeBanks (.seq fillPairs
  (.seq (copyBank 3 4) (setR 10 (.add (reg 1) (imm 1))))))

-- For mask s (register 11), table 5 maps each j to the bits of j outside s.
private def projHead := block
    [copyR 13 (imm 1), copyR 14 (reg 11), copyR 12 (imm 0), writeR 5 12 (imm 0)]
private def projChoose := Cmd.ifZ (.sub (reg 14) (reg 20)) (copyR 15 (reg 13)) (copyR 15 (imm 0))
private def projLevelHead := Cmd.seq (block [readR 18 7 14, setR 20 (.add (reg 18) (reg 18))])
  (.seq projChoose (copyR 14 (reg 18)))
private def projOne := block [readR 20 5 12, setR 20 (.add (reg 20) (reg 15)),
  setR 19 (.add (reg 13) (reg 12)), writeR 5 19 (reg 20)]
private def projLevel := Cmd.seq projLevelHead (.seq (loopR 12 13 projOne) (twiceR 13))
private def projection := Cmd.seq projHead (.whileNZ (.sub (reg 2) (reg 13)) projLevel)

private def bucketOne := Cmd.seq (readR 20 3 12) (.ifZ (val (reg 20)) .skip
  (block [readR 19 5 12, flipR 6 19]))
private def countOne := Cmd.seq (readR 19 5 12) (.ifZ (.sub (reg 12) (reg 19))
  (block [readR 20 6 12, setR 16 (.add (reg 16) (reg 20)), incR 17]) .skip)
private def superOne := Cmd.seq (block [readR 19 5 12, setR 20 (.sub (reg 12) (reg 19))])
  (.ifZ (.sub (reg 11) (reg 20)) (flipR 4 12) .skip)
private def actVote := Cmd.ifZ (.sub (reg 16) (reg 17)) .skip
    (.seq (writeR 9 11 (imm 1)) (loopR 12 2 superOne))
private def voteMask := Cmd.seq projection (.seq (loopR 12 2 (writeR 6 12 (imm 0)))
  (.seq (loopR 12 2 bucketOne) (.seq (block [copyR 16 (imm 0), copyR 17 (imm 0)])
  (.seq (loopR 12 2 countOne) (.seq (twiceR 16) actVote)))))

private def maskAtDegree := Cmd.seq (block [readR 21 8 11, incR 21])
  (.ifZ (.sub (reg 10) (reg 21)) (.ifZ (.sub (reg 21) (reg 10)) voteMask .skip) .skip)
private def runLayer := Cmd.seq (loopR 11 2 maskAtDegree) (.seq (copyBank 4 3) (decR 10))
private def layers := Cmd.whileNZ (val (reg 10)) runLayer

-- The two pointer registers receive their output only after the copy loop finishes.
private def copyHead := block [writeR 9 2 (imm 2), copyR 0 (imm 2), setR 1 (.add (reg 9) (imm 2))]
private def copyBody := block [Cmd.put (.ind 0) (val (dp 1)), incR 0, incR 1]
private def copyTest := Val.sub (imm 2) (dp 1)
private def copyTail := block
    [setR 1 (.sub (reg 1) (reg 0)), copyR 0 (dp 1), incR 1, copyR 1 (dp 1)]
private def moveOutput := Cmd.seq copyHead (.seq (.whileNZ copyTest copyBody) copyTail)

private def Within (c : Cmd) (s : Registers) (budget : ℕ) (post : Registers → Prop) : Prop :=
  ∃ t k, Runs c s t k ∧ k ≤ budget ∧ post t

private lemma Within.seq {c d s a b P Q} (hc : Within c s a P) (hd : ∀ u, P u → Within d u b Q) :
    Within (.seq c d) s (a + b) Q := by
  obtain ⟨u, k, h, hk, hu⟩ := hc
  obtain ⟨t, k', h', hk', ht⟩ := hd u hu
  exact ⟨t, k + k', h.seq h', by omega, ht⟩

private lemma Within.loop {v body n C} (I : ℕ → Registers → Prop)
    (step : ∀ i < n, ∀ s, I i s → v.eval s ≠ 0 ∧ Within body s C (I (i + 1)))
    (finish : ∀ s, I n s → v.eval s = 0) {i s} (hi : i ≤ n) (hs : I i s) :
    Within (.whileNZ v body) s ((n - i) * (v.code.length + 1 + C + 1) + (v.code.length + 1))
        (I n) := by
  by_cases h : i = n
  · subst i
    exact ⟨s, _, Runs.stop (finish s hs), by simp, hs⟩
  · obtain ⟨hpos, u, k, hu, hk, hI⟩ := step i (by omega) s hs
    obtain ⟨t, j, ht, hj, hfinal⟩ := Within.loop I step finish (i := i + 1) (by omega) hI
    refine ⟨t, _, Runs.again hpos hu ht, ?_, hfinal⟩
    rw [show n - i = (n - (i + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega
termination_by n - i

private lemma Within.weaken {c s a b P Q} (h : Within c s a P) (hab : a ≤ b)
    (hp : ∀ t, P t → Q t) : Within c s b Q := by
  obtain ⟨t, k, hr, hk, ht⟩ := h
  exact ⟨t, k, hr, hk.trans hab, hp t ht⟩

private def SizeInv (s : Registers) (m i : ℕ) (t : Registers) :=
  t 2 = 2 ^ i ∧ t 3 = m - i ∧ ∀ j, j ≠ 2 → j ≠ 3 → t j = s j

private lemma computeSize_spec (s : Registers) : Within computeSize s (9 * s 0 + 6)
    (SizeInv s (s 0) (s 0)) := by
  let m := s 0
  have hstart : Within sizeHead s 4 (SizeInv s m 0) := by
    refine ⟨_, _, by repeat' first | apply Runs.seq | exact Runs.put | exact Runs.skip, ?_, ?_⟩
    · decide
    · refine ⟨by rfl, by simp [Val.eval, operand, dst, m], ?_⟩
      intro j h₂ h₃
      simp [dst, h₂, h₃]
  have step (i : ℕ) (hi : i < m) (t : Registers) (h : SizeInv s m i t) :
      (val (reg 3)).eval t ≠ 0 ∧ Within (block [twiceR 2, decR 3]) t 6 (SizeInv s m (i + 1)) := by
    obtain ⟨h₂, h₃, hf⟩ := h
    refine ⟨by simpa [Val.eval, operand, h₃] using Nat.sub_ne_zero_of_lt hi, ?_⟩
    refine ⟨_, _, by repeat' first | apply Runs.seq | exact Runs.put | exact Runs.skip, ?_, ?_⟩
    · decide
    · refine ⟨?_, ?_, ?_⟩
      · simp [Val.eval, operand, dst, h₂, pow_succ, Nat.mul_two]
      · simp [Val.eval, operand, dst, h₃, Nat.sub_sub]
      · intro j hj h'j
        simp [dst, hj, h'j, hf j hj h'j]
  have final (t : Registers) (h : SizeInv s m m t) : (val (reg 3)).eval t = 0 := by
    simp [Val.eval, operand, h.2.1]
  have hloop (t : Registers) (h : SizeInv s m 0 t) :=
    Within.loop (SizeInv s m) step final (Nat.zero_le m) h
  exact (hstart.seq hloop).weaken (by change 4 + ((m - 0) * 9 + 2) ≤ 9 * m + 6; omega) (fun _ h ↦ h)

private structure ShiftInv (s : Registers) (n i : ℕ) (t : Registers) : Prop where
  counter : t 2 = n + 1 - i
  header : ∀ j < 2, t j = s j
  unread : ∀ j, 4 ≤ j → j ≤ n + 1 - i → t j = s j
  moved : ∀ j, n + 1 - i < j → j ≤ n + 1 → t (j + 62) = s j
  far : ∀ j, n + 64 ≤ j → t j = s j

private lemma shiftStep {s t n i} (hi : i < n - 2) (inv : ShiftInv s n i t) :
    Within indexDownBody t 8 (ShiftInv s n (i + 1)) := by
  obtain ⟨hc, hh, hu, hd, hf⟩ := inv
  have hin : 4 ≤ n + 1 - i := by omega
  have he := hu (n + 1 - i) hin le_rfl
  refine ⟨_, _, by repeat' first | apply Runs.seq | exact Runs.put | exact Runs.skip, ?_, ?_⟩
  · decide
  · constructor
    · simp (disch := omega) [Val.eval, dst, operand, hc, Nat.sub_sub]
    · intro j hj
      simp (disch := omega) [Val.eval, operand, dst, hc, hh j hj]
    · intro j h₁ h₂
      have h := hu j h₁ (by omega)
      simp (disch := omega) [Val.eval, operand, dst, hc, h]
    · intro j h₁ h₂
      by_cases hj : j = n + 1 - i
      · subst j
        simp (disch := omega) [Val.eval, operand, dst, hc, he]
      · have h := hd j (by omega) h₂
        simp (disch := omega) [Val.eval, operand, dst, hc, h]
    · intro j hj
      simp (disch := omega) [Val.eval, operand, dst, hc, hf j hj]

private lemma shiftLoop {s t n} (hn : 2 ≤ n) (inv : ShiftInv s n 0 t) :
    Within indexDown t ((n - 2) * 12 + 3) (ShiftInv s n (n - 2)) := by
  have h := Within.loop (v := .sub (reg 2) (imm 3)) (body := indexDownBody) (I := ShiftInv s n)
    (n := n - 2) (C := 8) (by
      intro i hi u hI
      exact ⟨by simp [Val.eval, operand, hI.counter]; omega, shiftStep hi hI⟩) (by
      intro u hI
      simp [Val.eval, operand, hI.counter]
      omega) (Nat.zero_le (n - 2)) inv
  exact h

private structure Relocated (s : Registers) (n : ℕ) (t : Registers) : Prop where
  header : ∀ j < 2, t j = s j
  word : ∀ j < n, t (64 + j) = s (j + 2)
  far : ∀ j, n + 64 ≤ j → t j = s j

private lemma moveInput_spec (s : Registers) {n : ℕ} (he : n = 2 ^ s 0) (hn : 2 ≤ n) :
    Within (moveInput (s 2) (s 3)) s (9 * s 0 + 6 + (3 + ((n - 2) * 12 + 3 + 4)))
        (Relocated s n) := by
  apply (computeSize_spec s).seq
  intro t ⟨h₂, _, hf⟩
  have hinc : Within (incR 2) t 3 (ShiftInv s n 0) := by
    refine ⟨_, _, Runs.put, by decide, ?_⟩
    constructor
    · simp [Val.eval, operand, dst, h₂, he]
    · intro j hj
      simp (disch := omega) [dst, hf]
    · intro j hj _
      simp (disch := omega) [dst, hf]
    · simp only [Nat.sub_zero]
      omega
    · intro j hj
      simp (disch := omega) [dst, hf]
  apply hinc.seq
  intro u hu
  apply (shiftLoop hn hu).seq
  intro v hv
  refine ⟨_, _, by repeat' first | apply Runs.seq | exact Runs.put | exact Runs.skip, ?_, ?_⟩
  · exact le_rfl
  · constructor
    · intro j hj
      simp (disch := omega) [dst, hv.header j hj]
    · intro j hj
      rcases Nat.lt_or_ge j 2 with h | h
      · interval_cases j <;> rfl
      · have hm := hv.moved (j + 2) (by omega) (by omega)
        rw [show j + 2 + 62 = 64 + j by omega] at hm
        simp (disch := omega) [dst, hm]
    · intro j hj
      simp (disch := omega) [dst, hv.far j hj]

private lemma Within.choose {s yes no P cost} (k : ℕ)
    (h : Within (if s k = 0 then yes else no) s cost P) :
    Within (.ifZ (val (reg k)) yes no) s (cost + 3) P := by
  split_ifs at h with hz <;> obtain ⟨t, c, hr, hc, ht⟩ := h
  · exact ⟨t, _, Runs.yes hz hr, by change 1 + 1 + c ≤ cost + 3; omega, ht⟩
  · exact ⟨t, _, Runs.no hz hr, by change 1 + 1 + c + 1 ≤ cost + 3; omega, ht⟩

private lemma relocate_spec (s : Registers) {n : ℕ} (he : n = 2 ^ s 0) (hn : 2 ≤ n)
    (h₂ : s 2 ≤ 1) (h₃ : s 3 ≤ 1) : Within relocate s
      (9 * s 0 + 6 + (3 + ((n - 2) * 12 + 3 + 4)) + 3 + 3) (Relocated s n) := by
  apply Within.choose
  split_ifs with h <;> apply Within.choose <;> split_ifs with h' <;>
    convert! moveInput_spec s he hn using 2 <;> omega

private structure CopyInv (base n : ℕ) (f : ℕ → ℕ) (i : ℕ) (s : Registers) : Prop where
  dstPtr : s 0 = i
  srcPtr : s 1 = base + i
  stopWord : s (base + n) = 2
  source : ∀ j < n, s (base + j) = f j
  copied : ∀ j, 2 ≤ j → j < i → s j = f j

private lemma copyStart {s base n f} (hb : 30 ≤ base) (h₂ : s 2 = n) (h₉ : s 9 = base)
    (data : ∀ j < n, s (base + j) = f j) : Within copyHead s 10 (CopyInv base n f 2) := by
  refine ⟨_, _, by repeat' first | apply Runs.seq | exact Runs.put | exact Runs.skip, ?_, ?_⟩
  · decide
  · constructor
    · rfl
    · simp (disch := omega) [Val.eval, operand, dst, h₂, h₉]
    · simp (disch := omega) [Val.eval, operand, dst, h₂, h₉]
    · intro j hj
      simp (disch := omega) [Val.eval, operand, dst, h₂, h₉, data j hj]
    · omega

private lemma copyOne {i n base f s} (hi : 2 ≤ i) (hin : i < n) (hb : n < base)
    (h : CopyInv base n f i s) : Within copyBody s 8 (CopyInv base n f (i + 1)) := by
  obtain ⟨h₀, h₁, hsent, hsource, hcopied⟩ := h
  refine ⟨_, _, by repeat' first | apply Runs.seq | exact Runs.put | exact Runs.skip, ?_, ?_⟩
  · decide
  · constructor
    · simp (disch := omega) [Val.eval, operand, dst, h₀]
    · simp (disch := omega) [Val.eval, operand, dst, h₀, h₁, Nat.add_assoc]
    · simp (disch := omega) [Val.eval, operand, dst, h₀, hsent]
    · intro j hj
      simp (disch := omega) [Val.eval, operand, dst, h₀, hsource j hj]
    · intro j hj hj'
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj') with hlt | rfl
      · simp (disch := omega) [Val.eval, operand, dst, h₀, hcopied j hj hlt]
      · simp (disch := omega) [Val.eval, operand, dst, h₀, h₁, hsource j hin]

private lemma copyEnd {n base f s} (hn : 2 ≤ n) (hb : n < base)
    (h : CopyInv base n f n s) : Within copyTail s 10 (fun t ↦ ∀ j < n, t j = f j) := by
  obtain ⟨h₀, h₁, _, hsource, hcopied⟩ := h
  have hz : s base = f 0 := by simpa using hsource 0 (by omega)
  have ho := hsource 1 (by omega)
  refine ⟨_, _, by repeat' first | apply Runs.seq | exact Runs.put | exact Runs.skip, ?_, ?_⟩
  · decide
  · intro j hj
    rcases Nat.lt_or_ge j 2 with hj' | hj'
    · interval_cases j <;> simp (disch := omega) [Val.eval, operand, dst, h₀, h₁, hz, ho]
    · simp (disch := omega) [Val.eval, operand, dst, hcopied j hj' hj]

private lemma moveOutput_spec {s : Registers} {n B : ℕ} {f : ℕ → ℕ} (h₂ : s 2 = n) (h₉ : s 9 = B)
    (hn : 2 ≤ n)
    (hB : n < B) (hb : 30 ≤ B) (data : ∀ j < n, s (B + j) = f j) (bit : ∀ j < n, f j ≤ 1) :
    Within moveOutput s (10 + ((n - 2) * 12 + 3 + 10)) (fun t ↦ ∀ j < n, t j = f j) := by
  apply (copyStart hb h₂ h₉ data).seq
  intro u hu
  let I := fun i t ↦ 2 ≤ i ∧ CopyInv B n f i t
  have loop := Within.loop (v := copyTest) (body := copyBody) (n := n) (C := 8) I (by
    intro i hi t ⟨hi₂, h⟩
    constructor
    · have hh := bit i hi
      simp [copyTest, Val.eval, operand, h.srcPtr, h.source i hi]
      omega
    · obtain ⟨u', j, hrun, hj, h'⟩ := copyOne hi₂ hi hB h
      exact ⟨u', j, hrun, hj, by omega, h'⟩) (by
    intro t h
    simp [copyTest, Val.eval, operand, h.2.srcPtr, h.2.stopWord]) hn (s := u) ⟨le_rfl, hu⟩
  exact loop.seq fun t ht ↦ copyEnd hn hB ht.2

private def coreCode := block [relocate, initTables, layers]
private def decoderCode := Cmd.seq coreCode moveOutput
private def decoderProgram := decoderCode.compile 0

end Cslib.CodingTheory.ReedMuller

namespace Cslib.CodingTheory.ReedMuller
open Cslib.Decidability

-- The core leaves the coefficients in bank 9; the final move copies them to the output registers.
private def CoreSpec (D : ℕ) : Prop := ∀ m r : ℕ, r < m → ∀ w : Bits m,
  let n := 2 ^ m
  let input := m :: r :: List.ofFn (fun j : Fin n ↦ (w (maskOf m j)).val)
  let a := majorityLogicDecode r w
  Within coreCode (ramInit input).regs (D * n ^ 2) fun s ↦
    s 2 = n ∧ n < s 9 ∧ 30 ≤ s 9 ∧ ∀ j < n, s (s 9 + j) = (a (maskOf m j)).val

private lemma finish_core {D : ℕ} (hc : CoreSpec D) {m r : ℕ} (hr : r < m) (w : Bits m) :
    let n := 2 ^ m
    let a := majorityLogicDecode r w
    let input := m :: r :: List.ofFn (fun j : Fin n ↦ (w (maskOf m j)).val)
    let out := ramExecN decoderProgram ((D + 35) * n ^ 2) (ramInit input)
    decoderProgram.length ≤ out.pc ∧ ∀ j : Fin n, out.regs j = (a (maskOf m j)).val := by
  let n := 2 ^ m
  let f (j : ℕ) := (majorityLogicDecode r w (maskOf m j)).val
  let input := m :: r :: List.ofFn (fun j : Fin n ↦ (w (maskOf m j)).val)
  have hn : 2 ≤ n := by
    exact (show 2 ^ 1 ≤ 2 ^ m from Nat.pow_le_pow_right (by decide) (by omega))
  have hc' := hc m r hr w
  have hd : Within decoderCode (ramInit input).regs (D * n ^ 2 + (10 + ((n - 2) * 12 + 3 + 10)))
      (fun t ↦ ∀ j < n, t j = f j) := by
    apply hc'.seq
    intro u ⟨h₂, hB, hb, data⟩
    exact moveOutput_spec h₂ rfl hn hB hb data fun j _ ↦
      Nat.le_of_lt_succ (ZMod.val_lt (majorityLogicDecode r w (maskOf m j)))
  obtain ⟨t, k, hk, hle, hf⟩ := hd
  obtain ⟨b, h⟩ := hk.sound decoderProgram 0 0
      (by intro i op e; simpa only [decoderProgram, Nat.zero_add] using e)
  have hh : ramExecN decoderProgram k (ramInit input) = ⟨decoderProgram.length, b, t⟩ := by
    simpa only [Travel, ramInit, decoderProgram, Cmd.length_compile, Nat.zero_add] using h
  have ht : k ≤ (D + 35) * n ^ 2 := by
    have hn' : n ≤ n ^ 2 := by nlinarith
    have hpos : 1 ≤ n ^ 2 := by omega
    rw [add_mul]
    omega
  have stable := ramExecN_eq_of_halted (by rw [hh] : decoderProgram.length ≤
    (ramExecN decoderProgram k (ramInit input)).pc) ht
  change decoderProgram.length ≤ (ramExecN decoderProgram ((D + 35) * n ^ 2) (ramInit input)).pc ∧
    ∀ j : Fin n, (ramExecN decoderProgram ((D + 35) * n ^ 2) (ramInit input)).regs j = f j
  rw [stable, hh]
  exact ⟨le_rfl, fun j ↦ hf j j.isLt⟩

end Cslib.CodingTheory.ReedMuller

namespace Cslib.CodingTheory.ReedMuller
open Cslib.Decidability Finset

-- Bank boundaries are multiples of the block length past the input shift.
private abbrev addr (n b j : ℕ) := 64 + (b - 3) * n + j
private structure Layout (n : ℕ) (s : Registers) : Prop where
  size : s 2 = n
  base : ∀ b, 3 ≤ b → b ≤ 9 → s b = addr n b 0
private structure Prepared (n r : ℕ) (w : ℕ → ℕ) (s : Registers) : Prop where
  order : s 1 = r
  cur : ∀ j < n, s (64 + j) = w j
  zero : ∀ z, 64 + n ≤ z → s z = 0
private structure Placed (n r : ℕ) (w : ℕ → ℕ)
    (s : Registers) : Prop extends Layout n s, Prepared n r w s where
  pos : s 12 = 0
  parent : s 19 = 0

private lemma place_spec {n r : ℕ} {w : ℕ → ℕ} {s : Registers} (h : Prepared n r w s)
    (hn : s 2 = n) :
    Within placeBanks s 24 (Placed n r w) := by
  obtain ⟨hr, hw, hz⟩ := h
  refine ⟨_, _, by repeat' first | apply Runs.seq | exact Runs.put | exact Runs.skip, ?_, ?_⟩
  · decide
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, rfl, rfl⟩
    · simpa [dst] using hn
    · intro b hlo hhi
      interval_cases b <;> simp [Val.eval, dst, operand, addr, hn] <;> omega
    · simpa [dst] using hr
    · intro j hj
      simpa (disch := omega) [dst] using hw j hj
    · intro z hz'
      simpa (disch := omega) [dst] using hz z hz'

private lemma Within.loopCost {v body n} (I : ℕ → Registers → Prop) (F cost : ℕ → ℕ)
    (price : ∀ i < n, F i + (v.code.length + 1 + cost i + 1) ≤ F (i + 1))
    (step : ∀ i < n, ∀ s, I i s → v.eval s ≠ 0 ∧ Within body s (cost i) (I (i + 1)))
    (finish : ∀ s, I n s → v.eval s = 0) {i s} (hi : i ≤ n) (hs : I i s) :
    Within (.whileNZ v body) s ((F n - F i) + (v.code.length + 1)) (I n) := by
  have mono {x y : ℕ} (hxy : x ≤ y) (hy : y ≤ n) : F x ≤ F y := by
    induction y, hxy using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hp := price k (by omega)
      exact le_trans (ih (by omega)) (by omega)
  by_cases h : i = n
  · subst i
    exact ⟨s, _, Runs.stop (finish s hs), by simp, hs⟩
  · obtain ⟨hz, u, k, hk, hc, hI⟩ := step i (by omega) s hs
    obtain ⟨t, j, hj, hj', ht⟩ :=
        Within.loopCost I F cost price step finish (i := i + 1) (by omega) hI
    have := price i (by omega)
    have := mono (x := i + 1) (y := n) (by omega) le_rfl
    exact ⟨t, _, Runs.again hz hk hj, by omega, ht⟩
termination_by n - i

-- Symbolic execution for straight-line register updates.
private lemma putCanon {s : Registers} {d v} {p x : ℕ} (hp : dst s d = p) (hx : v.eval s = x) :
    Runs (.put d v) s (Function.update s p x) (v.code.length + 1) := by
  rw [← hp, ← hx]
  exact Runs.put

local macro "ram_straight" cv:conv : tactic => `(tactic|
  repeat' first
    | apply Runs.seq
    | exact Runs.skip
    | (apply putCanon <;> (conv_lhs => $cv:conv) <;> rfl))

private structure PairI (q : Registers) (n i : ℕ) (t : Registers) : Prop where
  pos : t 12 = 2 * i
  par : t 19 = i
  frame : ∀ z, z < 12 ∨ (64 ≤ z ∧ z < 64 + 4 * n) ∨ 64 + 6 * n ≤ z → t z = q z
  half : ∀ j < 2 * i, t (64 + 4 * n + j) = j / 2
  pop : ∀ j, j < 2 * i ∨ j = 0 → t (64 + 5 * n + j) = (supp j).card

private lemma pair_next {q t : Registers} {n i : ℕ} (L : Layout n q) (hi : 2 * i + 1 < n)
    (H : PairI q n i t) : Within splitPair t 40 (PairI q n (i + 1)) := by
  obtain ⟨hp, hi', hf, half, pop⟩ := H
  have h7 : t 7 = 64 + 4 * n := (hf _ (Or.inl (by decide))).trans (L.base _ (by decide) (by decide))
  have h8 : t 8 = 64 + 5 * n := (hf _ (Or.inl (by decide))).trans (L.base _ (by decide) (by decide))
  have hv := pop i (by omega)
  have hev : (supp (2 * i)).card = (supp i).card := by
    rw [supp, List.toFinset_card_of_nodup Nat.bitIndices_nodup, Nat.bitIndices_two_mul]
    simp [supp, List.toFinset_card_of_nodup]
  have hod : (supp (2 * i + 1)).card = (supp i).card + 1 := by
    rw [supp, List.toFinset_card_of_nodup Nat.bitIndices_nodup, Nat.bitIndices_two_mul_add_one]
    simp [supp, List.toFinset_card_of_nodup]
  refine ⟨_, _, by ram_straight simp (disch :=
      omega) [Val.eval, dst, operand, h7, h8, hp, hi', hv], ?_, ?_⟩
  · decide
  · constructor
    · simp (disch := omega); omega
    · simp (disch := omega)
    · intro z hz
      simp (disch := omega) [hf z hz]
    · intro j hj
      rcases lt_or_ge j (2 * i) with h | h
      · simp (disch := omega) [half j h]
      · rcases (show j = 2 * i ∨ j = 2 * i + 1 by omega) with rfl | rfl <;>
          simp (disch := omega) [Nat.add_assoc]; omega
    · intro j hj
      by_cases h : j < 2 * i
      · simp (disch := omega) [pop j (Or.inl h)]
      · rcases (show j = 2 * i ∨ j = 2 * i + 1 by omega) with rfl | rfl
        · simpa (disch := omega) using hev.symm
        · simpa (disch := omega) [Nat.add_assoc] using hod.symm

-- Finish the half-index and popcount tables, then copy between disjoint banks.
private lemma pairs_all {n r : ℕ} {w q} (H : Placed n r w q) (hn : n = 2 * (n / 2)) :
    Within fillPairs q ((n / 2) * 44 + 3) (PairI q n (n / 2)) := by
  have hstart : PairI q n 0 q := by
    refine ⟨by simpa using H.pos, H.parent, fun _ _ ↦ rfl, by simp, ?_⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    simpa [supp] using H.zero (64 + 5 * n) (by omega)
  apply Within.loop (PairI q n) (n := n / 2) (i := 0) (C := 40) (hs := hstart) (hi := Nat.zero_le _)
  · intro i hi t ht
    have h₂ := (ht.frame 2 (Or.inl (by decide))).trans H.size
    exact ⟨by simp [Val.eval, operand, h₂, ht.pos]; omega, pair_next H.toLayout (by omega) ht⟩
  · intro t ht
    have h₂ := (ht.frame 2 (Or.inl (by decide))).trans H.size
    simp [Val.eval, operand, h₂, ht.pos, ← hn]

private lemma forR {idx bound n C : ℕ} {s body} (I : ℕ → Registers → Prop)
    (init : I 0 (Function.update s idx 0))
    (indices : ∀ j t, I j t → t idx = j ∧ t bound = n)
    (step : ∀ j < n, ∀ t, I j t → Within (.seq body (incR idx)) t C (I (j + 1))) :
    Within (loopR idx bound body) s (2 + (n * (C + 4) + 3)) (I n) := by
  have first : Within (copyR idx (imm 0)) s 2 (I 0) := ⟨_, _, Runs.put, le_rfl, init⟩
  apply first.seq
  intro t ht
  have h := Within.loop (v := .sub (reg bound) (reg idx)) I (i := 0) (hs := ht) (C := C) (by
    intro j hj u hu
    obtain ⟨hi, hb⟩ := indices j u hu
    exact ⟨by simpa [Val.eval, operand, hi, hb] using Nat.sub_ne_zero_of_lt hj, step j hj u hu⟩) (by
    intro u hu
    obtain ⟨hi, hb⟩ := indices n u hu
    simp [Val.eval, operand, hi, hb]) (Nat.zero_le n)
  change Within _ t ((n - 0) * (2 + 1 + C + 1) + (2 + 1)) _ at h
  simpa only [Nat.sub_zero, show 2 + 1 + C + 1 = C + 4 by omega] using h

private abbrev savedCopy (z : ℕ) := z ≠ 12 ∧ z ≠ 20 ∧ z ≠ 28 ∧ z ≠ 29
private structure Copied (q : Registers) (src dest n i : ℕ) (t : Registers) : Prop where
  kept : ∀ z, savedCopy z → (z < dest ∨ dest + n ≤ z) → t z = q z
  data : ∀ j < i, t (dest + j) = q (src + j)

private lemma copy_bank {src dest n : ℕ} {q : Registers} (L : Layout n q)
    (hs : 3 ≤ src) (hs' : src ≤ 9) (hd : 3 ≤ dest) (hd' : dest ≤ 9)
    (dis : q src + n ≤ q dest ∨ q dest + n ≤ q src) :
    Within (copyBank src dest) q (2 + (n * 17 + 3)) (Copied q (q src) (q dest) n n) := by
  have hbase : 64 ≤ q dest := by rw [L.base _ hd hd']; simp [addr]
  have hsrc : 64 ≤ q src := by rw [L.base _ hs hs']; simp [addr]
  let I := fun i t ↦ t 12 = i ∧ Copied q (q src) (q dest) n i t
  have compact := forR (idx := 12) (bound := 2) (C := 13) (s := q)
    (body := block [readR 20 src 12, writeR dest 12 (reg 20)]) I (by
      refine ⟨Function.update_self .., ⟨?_, by simp⟩⟩
      intro z hz _
      exact Function.update_of_ne hz.1 ..) (by
      intro i t ⟨hi, H⟩
      exact ⟨hi, (H.kept 2 (by decide) (Or.inl (by omega))).trans L.size⟩) (by
      intro i hi t ⟨hi', H⟩
      have hS := H.kept src (by unfold savedCopy; omega) (Or.inl (by omega))
      have hD := H.kept dest (by unfold savedCopy; omega) (Or.inl (by omega))
      have hval := H.kept (q src + i) (by unfold savedCopy; omega) (by omega)
      refine ⟨_, _, by ram_straight simp (disch :=
          omega) [Val.eval, dst, operand, hi', hS, hD, hval], ?_, ?_⟩
      · exact le_rfl
      · refine ⟨by simp (disch := omega), ⟨?_, ?_⟩⟩
        · intro z hz hpos
          obtain ⟨h₁, h₂, h₃, h₄⟩ := hz
          simpa (disch := omega) using H.kept z ⟨h₁, h₂, h₃, h₄⟩ hpos
        · intro j hj
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
          · simpa (disch := omega) using H.data j h
          · simp (disch := omega))
  exact compact.weaken le_rfl fun _ h ↦ h.2

private lemma Layout.low {n} {s t : Registers} (H : Layout n s)
    (h : ∀ z < 10, t z = s z) : Layout n t := by
  exact ⟨(h _ (by decide)).trans H.size, fun b hb hb' ↦ (h b (by omega)).trans (H.base b hb hb')⟩

private structure Tables (n : ℕ) (s : Registers) : Prop extends Layout n s where
  half : ∀ j < n, s (64 + 4 * n + j) = j / 2
  pop : ∀ j < n, s (64 + 5 * n + j) = (supp j).card

private structure StartLayer (m : ℕ) (w a : Bits m) (k : ℕ)
    (s : Registers) : Prop extends Tables (2 ^ m) s where
  degree : s 10 = k
  coeff : ∀ j < 2 ^ m, s (64 + 6 * 2 ^ m + j) = (a (maskOf m j)).val
  cur : ∀ j < 2 ^ m, s (64 + j) = (w (maskOf m j) - ev a (maskOf m j)).val
  next : ∀ j < 2 ^ m, s (64 + 2 ^ m + j) = (w (maskOf m j) - ev a (maskOf m j)).val

private lemma init_spec {m r} {w : Bits m} {s : Registers} (hm : s 0 = m) (hr : r < m)
    (P : Prepared (2 ^ m) r (fun j ↦ (w (maskOf m j)).val) s) :
    Within initTables s (110 * 2 ^ m) (StartLayer m w (fun _ ↦ 0) (r + 1)) := by
  let n := 2 ^ m
  have hn : 2 ≤ n := (show 2 ^ 1 ≤ 2 ^ m from Nat.pow_le_pow_right (by decide) (by omega))
  have he : n = 2 * (n / 2) := by
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [n, hm', pow_succ, mul_comm]
  apply Within.weaken (P := StartLayer m w (fun _ ↦ 0) (r + 1)) (a :=
      9 * s 0 + 6 + (24 + ((n / 2) * 44 + 3 + (2 + (n * 17 + 3) + 3))))
  · apply (computeSize_spec s).seq
    intro t ⟨h₂, _, hf⟩
    have Pt : Prepared n r (fun j ↦ (w (maskOf m j)).val) t := by
      exact ⟨(hf 1 (by decide) (by decide)).trans P.order,
        fun j hj ↦ (hf _ (by omega) (by omega)).trans (P.cur j hj),
        fun z hz ↦ (hf z (by omega) (by omega)).trans (P.zero z hz)⟩
    apply (place_spec Pt (by simpa only [hm] using h₂)).seq
    intro q pl
    apply (pairs_all pl he).seq
    intro u H
    have L := pl.toLayout.low fun z hz ↦ H.frame z (Or.inl (by omega))
    have h3 : u 3 = 64 := (L.base 3 (by decide) (by decide)).trans (by simp [addr])
    have h4 : u 4 = 64 + n := (L.base 4 (by decide) (by decide)).trans (by simp [addr])
    apply (copy_bank L (src := 3) (dest := 4) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by omega))).seq
    intro v C
    have lo (z : ℕ) (hz : z < 12) : v z = u z := C.kept z (by unfold savedCopy; omega) (by omega)
    have hv₁ : v 1 = r := (lo 1 (by decide)).trans ((H.frame _ (Or.inl (by decide))).trans pl.order)
    have curr (j : ℕ) (hj : j < n) : u (64 + j) = (w (maskOf m j)).val :=
      (H.frame _ (Or.inr (Or.inl ⟨by omega, by omega⟩))).trans (pl.cur j hj)
    refine ⟨_, _, Runs.put, le_rfl, ?_⟩
    constructor
    · constructor
      · apply L.low
        intro z hz
        simpa (disch := omega) [dst] using lo z (by omega)
      · intro j hj
        have hval := H.half j (by omega)
        have h := C.kept (64 + 4 * n + j) (by unfold savedCopy; omega) (by omega)
        simpa (disch := omega) [dst] using h.trans hval
      · intro j hj
        have hval := H.pop j (Or.inl (by omega))
        have h := C.kept (64 + 5 * n + j) (by unfold savedCopy; omega) (by omega)
        simpa (disch := omega) [dst] using h.trans hval
    · simp [dst, Val.eval, operand, hv₁]
    · intro j hj
      have h := C.kept (64 + 6 * n + j) (by unfold savedCopy; omega) (by omega)
      have hf' := H.frame (64 + 6 * n + j) (Or.inr (Or.inr (by omega)))
      simpa (disch := omega) [dst] using h.trans (hf'.trans (pl.zero _ (by omega)))
    · intro j hj
      have h := C.kept (64 + j) (by unfold savedCopy; omega) (by omega)
      simpa (disch := omega) [dst, ev] using h.trans (curr j hj)
    · intro j hj
      have h := C.data j hj
      rw [h3, h4] at h
      simpa (disch := omega) [dst, ev] using h.trans (curr j hj)
  · have hm' : m < n := Nat.lt_two_pow_self
    rw [hm]; change _ ≤ 110 * n; omega
  · exact fun _ h ↦ h

-- Doubling the initialized prefix appends one bit to every projected index.
private abbrev projKeep (n z : ℕ) := z ≤ 11 ∨ 64 ≤ z ∧ (z < 64 + 2 * n ∨ 64 + 3 * n ≤ z)
private abbrev agree (P : ℕ → Prop) (q t : Registers) := ∀ z, P z → t z = q z
private structure ProjStage (q : Registers) (mask n k : ℕ) (t : Registers) : Prop where
  keep : agree (projKeep n) q t
  stride : t 13 = 2 ^ k
  residue : t 14 = mask / 2 ^ k
  data : ∀ j < 2 ^ k, t (64 + 2 * n + j) = proj mask j
private structure Chunk (q : Registers) (mask n k j : ℕ) (t : Registers) : Prop where
  keep : agree (projKeep n) q t
  stride : t 13 = 2 ^ k
  residue : t 14 = mask / 2 ^ (k + 1)
  shift : t 15 = if mask.testBit k then 0 else 2 ^ k
  data : ∀ x < 2 ^ k + j, t (64 + 2 * n + x) = proj mask x

private lemma proj_start {q mask n} (L : Layout n q) (hs : q 11 = mask) (hn : 0 < n) :
    Within projHead q 11 (ProjStage q mask n 0) := by
  have h5 : q 5 = 64 + 2 * n := L.base _ (by decide) (by decide)
  refine ⟨_, _, by ram_straight simp (disch := omega) [dst, Val.eval, operand, h5, hs], ?_, ?_⟩
  · decide
  · constructor
    · intro z hz
      change z ≤ 11 ∨ _ at hz
      simp (disch := omega)
    · simp (disch := omega)
    · simp (disch := omega)
    · intro j hj
      have : j = 0 := by simpa using hj
      subst j
      simp (disch := omega) [proj, pack, supp]

private lemma proj_level_head {q t n k mask} (hb : mask < n) (T : Tables n q)
    (H : ProjStage q mask n k t) :
    Within projLevelHead t 20 (Chunk q mask n k 0) := by
  obtain ⟨hf, hd, ht, hdata⟩ := H
  let a := mask / 2 ^ k
  have ha : a < n := (Nat.div_le_self ..).trans_lt hb
  have h7 : t 7 = 64 + 4 * n := (hf _ (Or.inl (by decide))).trans (T.base _ (by decide) (by decide))
  have hq : t (64 + 4 * n + a) = a / 2 :=
      (hf _ (Or.inr ⟨by omega, Or.inr (by omega)⟩)).trans (T.half a ha)
  have hnext : a / 2 = mask / 2 ^ (k + 1) := by simp [a, Nat.div_div_eq_div_mul, pow_succ]
  change t 14 = a at ht
  have he : (mask.testBit k = true) ↔ a % 2 = 1 := by simp [a, Nat.testBit_eq_decide_div_mod_eq]
  cases hbit : mask.testBit k with
  | false =>
    have hz : a - (a / 2 + a / 2) = 0 :=
        (show ∀ x : ℕ, x%2 ≠ 1 → x - (x / 2 + x / 2) = 0 by omega) a
      (fun h ↦ Bool.noConfusion (hbit.symm.trans (he.mpr h)))
    refine ⟨_, _, by
      apply Runs.seq
      · ram_straight simp (disch := omega) [dst, Val.eval, operand, h7, ht, hq]
      · apply Runs.seq
        · apply Runs.yes (by simp (disch := omega) [Val.eval, operand, ht, hz])
          ram_straight simp (disch := omega) [dst, Val.eval, operand, hd]
        · ram_straight simp (disch := omega) [dst, Val.eval, operand], ?_, ?_⟩
    · decide
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro z hz'; unfold projKeep at hz'; simp (disch := omega) [hf z hz']
      · simpa using hd
      · simpa using hnext
      · simp [hbit]
      · intro x hx; simpa (disch := omega) using hdata x (by omega)
  | true =>
    have hz : a - (a / 2 + a / 2) ≠ 0 :=
        (show ∀ x : ℕ, x%2 = 1 → x - (x / 2 + x / 2) ≠ 0 by omega) a (he.mp hbit)
    refine ⟨_, _, by
      apply Runs.seq
      · ram_straight simp (disch := omega) [dst, Val.eval, operand, h7, ht, hq]
      · apply Runs.seq
        · apply Runs.no (by simpa (disch := omega) [Val.eval, operand, ht] using hz)
          ram_straight simp (disch := omega) [dst, Val.eval, operand]
        · ram_straight simp (disch := omega) [dst, Val.eval, operand], ?_, ?_⟩
    · decide
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro z hz'; unfold projKeep at hz'; simp (disch := omega) [hf z hz']
      · simpa using hd
      · simpa using hnext
      · simp [hbit]
      · intro x hx; simpa (disch := omega) using hdata x (by omega)

private lemma chunk_for {q t k n mask} (T : Tables n q) (H : Chunk q mask n k 0 t)
    (hcap : 2 ^ k + 2 ^ k ≤ n) :
    Within (loopR 12 13 projOne) t (2 + (2 ^ k * 23 + 3)) (Chunk q mask n k (2 ^ k)) := by
  let d := 2 ^ k
  let I (j : ℕ) (u : Registers) := u 12 = j ∧ Chunk q mask n k j u
  have run := forR (idx := 12) (bound := 13) (n := d) (C := 19) (body := projOne) (s := t) I (by
    obtain ⟨hf, hd, ha, hs, hdata⟩ := H
    refine ⟨Function.update_self .., ⟨?_, by simpa using hd, by simpa using ha, by simpa using
        hs, ?_⟩⟩
    · intro z hz; unfold projKeep at hz; simpa (disch := omega) using hf z hz
    · intro x hx; simpa (disch := omega) using hdata x hx) (fun _ _ h ↦ ⟨h.1, h.2.stride⟩) (by
    intro j hj u ⟨hi, hf, hd, ha, hs, hdata⟩
    change u 13 = d at hd
    have h5 : u 5 = 64 + 2 * n :=
        (hf _ (Or.inl (by decide))).trans (T.base _ (by decide) (by decide))
    have hval := hdata j (by omega)
    have hv' : proj mask j + (if mask.testBit k then 0 else d) = proj mask (d + j) :=
        (proj_high hj).symm
    change u 15 = (if mask.testBit k then 0 else d) at hs
    refine ⟨_, _, by ram_straight simp (disch :=
        omega) [Val.eval, dst, operand, h5, hd, hs, hi, hval, hv'], ?_, ?_⟩
    · decide
    · refine ⟨by simp (disch := omega), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
      · intro z hz; unfold projKeep at hz; simpa (disch := omega) using hf z hz
      · simpa (disch := omega) using hd
      · simpa (disch := omega) using ha
      · simpa (disch := omega) using hs
      · intro x hx
        change x < d + (j + 1) at hx
        rcases lt_or_eq_of_le (show x ≤ d + j by omega) with h | rfl
        · simpa (disch := omega) using hdata x h
        · simp (disch := omega) [Nat.add_assoc])
  exact run.weaken le_rfl fun _ h ↦ h.2

private lemma proj_level_spec {q t n k mask} (T : Tables n q) (H : ProjStage q mask n k t)
    (hs : mask < n) (hcap : 2 ^ k + 2 ^ k ≤ n) :
    Within projLevel t (28 + 23 * 2 ^ k) (ProjStage q mask n (k + 1)) := by
  apply Within.weaken (P := ProjStage q mask n (k + 1)) (a := 20 + ((2 + (2 ^ k * 23 + 3)) + 3))
  · apply (proj_level_head hs T H).seq
    intro u hu
    apply (chunk_for T hu hcap).seq
    intro v ⟨hf, hd, ha, _, hdata⟩
    refine ⟨_, _, Runs.put, le_rfl, ⟨?_, ?_, ?_, ?_⟩⟩
    · intro z hz; unfold projKeep at hz; simpa (disch := omega) [dst] using hf z hz
    · simp [Val.eval, dst, operand, hd, pow_succ, Nat.mul_two]
    · simpa [dst] using ha
    · intro j hj
      rw [pow_succ, Nat.mul_two] at hj
      simpa (disch := omega) [dst] using hdata j hj
  · omega
  · exact fun _ h ↦ h

private structure Projected (q : Registers) (n mask : ℕ) (t : Registers) : Prop where
  keep : agree (projKeep n) q t
  data : ∀ j < n, t (64 + 2 * n + j) = proj mask j

private lemma projection_spec {m mask} {q : Registers} (T : Tables (2 ^ m) q) (hm : q 11 = mask)
    (hs : mask < 2 ^ m) :
    Within projection q (61 * 2 ^ m) (Projected q (2 ^ m) mask) := by
  let n := 2 ^ m
  let I := ProjStage q mask n
  apply Within.weaken (a := 11 + ((60 * n - 60 * 2 ^ 0) + 3)) (P := I m)
  · apply (proj_start T.toLayout hm (by positivity)).seq
    intro u hu
    exact Within.loopCost I (fun k ↦ 60 * 2 ^ k) (fun k ↦ 28 + 23 * 2 ^ k) (by
      intro k hk
      change 60 * 2 ^ k + (2 + 1 + (28 + 23 * 2 ^ k) + 1) ≤ 60 * 2 ^ (k + 1)
      rw [pow_succ]
      have h : 0 < 2 ^ k := by positivity
      omega) (by
      intro k hk u H
      have hcap : 2 ^ k + 2 ^ k ≤ n := by simpa [pow_succ, Nat.mul_two] using
          (Nat.pow_le_pow_right (n := 2) (by decide) (Nat.succ_le_of_lt hk))
      have h₂ := (H.keep 2 (Or.inl (by decide))).trans T.size
      have hpos : 0 < 2 ^ k := by positivity
      exact ⟨by simp [Val.eval, operand, h₂, H.stride]; omega, proj_level_spec T H hs hcap⟩) (by
      intro v H
      simp [Val.eval, operand, (H.keep 2 (Or.inl (by decide))).trans T.size, H.stride])
      (i := 0) (Nat.zero_le m) hu
  · change 11 + (60 * n - 60 * 1 + 3) ≤ 61 * n; omega
  · exact fun _ h ↦ ⟨h.keep, h.data⟩

-- Scatter the residual bits into buckets indexed by their fixed coordinates.
private abbrev protectedCell (z : ℕ) := z ≤ 11 ∨ 64 ≤ z
private abbrev outside (base n z : ℕ) := z ≤ 11 ∨ 64 ≤ z ∧ (z < base ∨ base + n ≤ z)
private structure BankAt (q : Registers) (base n len : ℕ) (d : ℕ → ℕ) (t : Registers) : Prop where
  frame : agree (outside base n) q t
  cells : ∀ x < len, t (base + x) = d x

private lemma zero_spec {q n} (L : Layout n q) :
    Within (loopR 12 2 (writeR 6 12 (imm 0))) q (2 + (n * 12 + 3)) (BankAt q (64 + 3 * n) n n
        (fun _ ↦ 0)) := by
  let b := 64 + 3 * n
  let I (i : ℕ) (u : Registers) := u 12 = i ∧ BankAt q b n i (fun _ ↦ 0) u
  have run := forR (idx := 12) (bound := 2) (C := 8) (s := q) (body := writeR 6 12 (imm 0)) I (by
    refine ⟨Function.update_self .., ⟨?_, by simp⟩⟩
    intro z hz; unfold outside at hz; simp (disch := omega))
    (fun _ _ h ↦ ⟨h.1, (h.2.frame _ (Or.inl (by decide))).trans L.size⟩) (by
    intro i hi u ⟨hi', hf, hdata⟩
    have h6 : u 6 = b := (hf _ (Or.inl (by decide))).trans (L.base _ (by decide) (by decide))
    have hb : 64 ≤ b := by simp [b]
    refine ⟨_, _, by ram_straight simp (disch :=
        omega) [Val.eval, operand, dst, hi', h6], by decide, ?_⟩
    refine ⟨by simp (disch := omega), ⟨?_, ?_⟩⟩
    · intro z hz; unfold outside at hz; simpa (disch := omega) using hf z hz
    · intro x hx
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hx) with h | rfl
      · simpa (disch := omega) using hdata x h
      · simp (disch := omega))
  exact run.weaken le_rfl fun _ h ↦ h.2

private abbrev parsum (mask i x : ℕ) (f : ℕ → ZMod 2) : ZMod 2 :=
    ∑ j ∈ range i, if proj mask j = x then f j else 0
private lemma toggle_val (v : ZMod 2) : 1 - v.val = (v + 1).val := by revert v; decide
private lemma bit_cases (v : ZMod 2) : v = 0 ∨ v = 1 := by revert v; decide

private lemma scatter_spec {q mask n} {f : ℕ → ZMod 2} (L : Layout n q)
    (hq : ∀ j < n, q (64 + j) = (f j).val) (hp : ∀ j < n, q (64 + 2 * n + j) = proj mask j)
    (hz : ∀ j < n, q (64 + 3 * n + j) = 0) :
    Within (loopR 12 2 bucketOne) q (2 + (n * 29 + 3))
      (BankAt q (64 + 3 * n) n n (fun x ↦ (parsum mask n x f).val)) := by
  let b := 64 + 3 * n
  let I (i : ℕ) (t : Registers) := t 12 = i ∧ BankAt q b n n (fun x ↦ (parsum mask i x f).val) t
  have run := forR (idx := 12) (bound := 2) (C := 25) (s := q) (n := n) (body := bucketOne) I (by
    refine ⟨Function.update_self .., ⟨?_, ?_⟩⟩
    · intro z h; unfold outside at h; simp (disch := omega)
    · intro x hx; simpa (disch := omega) [b, parsum] using hz x hx)
    (fun _ _ h ↦ ⟨h.1, (h.2.frame _ (Or.inl (by decide))).trans L.size⟩) (by
    intro i hi u ⟨hi', hf, hdata⟩
    have h3 : u 3 = 64 := (hf _ (Or.inl (by decide))).trans
        ((L.base _ (by decide) (by decide)).trans (by simp [addr]))
    have h5 : u 5 = 64 + 2 * n :=
        (hf _ (Or.inl (by decide))).trans (L.base _ (by decide) (by decide))
    have h6 : u 6 = b := (hf _ (Or.inl (by decide))).trans (L.base _ (by decide) (by decide))
    have hb : 64 ≤ b := by simp [b]
    have hval : u (64 + i) = (f i).val :=
        (hf _ (Or.inr ⟨by omega, Or.inl (by dsimp [b]; omega)⟩)).trans (hq i hi)
    have hpi : u (64 + 2 * n + i) = proj mask i :=
        (hf _ (Or.inr ⟨by omega, Or.inl (by dsimp [b]; omega)⟩)).trans (hp i hi)
    have hlt := (proj_le mask i).trans_lt hi
    have hv := hdata (proj mask i) hlt
    rcases bit_cases (f i) with he | he
    · rw [he] at hval
      refine ⟨_, _, by
        apply Runs.seq
        · apply Runs.seq
          · ram_straight simp (disch := omega) [Val.eval, operand, dst, hi', h3, hval]
          · exact Runs.yes (by rfl) Runs.skip
        · ram_straight simp (disch := omega) [Val.eval, operand, dst, hi'], by decide, ?_⟩
      refine ⟨by simp, ⟨?_, ?_⟩⟩
      · intro z h; unfold outside at h; simpa (disch := omega) using hf z h
      · intro x hx; simpa (disch := omega) [parsum, sum_range_succ, he] using hdata x hx
    · rw [he] at hval
      refine ⟨_, _, by
        apply Runs.seq
        · apply Runs.seq
          · ram_straight simp (disch := omega) [Val.eval, operand, dst, hi', h3, hval]
          · apply Runs.no (by simp [Val.eval, operand])
            ram_straight simp (disch := omega) [Val.eval, operand, dst, hi', h5, h6, hpi, hv]
        · ram_straight simp (disch := omega) [Val.eval, operand, dst, hi'], by decide, ?_⟩
      refine ⟨by simp, ⟨?_, ?_⟩⟩
      · intro z h; unfold outside at h; simpa (disch := omega) using hf z h
      · intro x hx; by_cases hit : proj mask i = x
        · subst x
          simpa (disch := omega) [parsum, sum_range_succ, he] using
              toggle_val (parsum mask i (proj mask i) f)
        · simpa (disch := omega) [parsum, sum_range_succ, he, hit] using hdata x hx)
  exact run.weaken le_rfl fun _ h ↦ h.2

-- Count each face once, at its unique index with no free bits set.
private abbrev numFaces (s i : ℕ) := ∑ j ∈ range i, if j ≤ proj s j then 1 else 0
private abbrev numOnes (s i : ℕ) (b : ℕ → ℕ) := ∑ j ∈ range i, if j ≤ proj s j then b j else 0
private structure Totals (q : Registers) (mask i : ℕ) (bucket : ℕ → ℕ) (t : Registers) : Prop where
  kept : agree protectedCell q t
  ones : t 16 = numOnes mask i bucket
  faces : t 17 = numFaces mask i

private lemma totals_spec {q n mask} {b : ℕ → ℕ} (L : Layout n q)
    (hp : ∀ j < n, q (64 + 2 * n + j) = proj mask j) (hv : ∀ j < n, q (64 + 3 * n + j) = b j) :
    Within (.seq (block [copyR 16 (imm 0), copyR 17 (imm 0)]) (loopR 12 2 countOne)) q
      (4 + (2 + (n * 27 + 3))) (Totals q mask n b) := by
  have clearCounts : Within (block [copyR 16 (imm 0), copyR 17 (imm 0)]) q 4 (Totals q mask 0 b) :=
      by
    refine ⟨_, _, by ram_straight simp [Val.eval, operand, dst], by decide,
        ⟨?_, by simp [numOnes], by simp [numFaces]⟩⟩
    intro z hz; unfold protectedCell at hz; simp (disch := omega)
  apply clearCounts.seq
  intro u hu
  let I (i : ℕ) (t : Registers) := t 12 = i ∧ Totals q mask i b t
  have run := forR (idx := 12) (bound := 2) (n := n) (C := 23) (s := u) (body := countOne) I (by
    refine ⟨Function.update_self .., ⟨?_, by simpa using hu.ones, by simpa using hu.faces⟩⟩
    intro z hz; unfold protectedCell at hz; simpa (disch := omega) using hu.kept z hz)
    (fun _ _ h ↦ ⟨h.1, (h.2.kept _ (Or.inl (by decide))).trans L.size⟩) (by
    intro i hi t ⟨hx, hf, ho, hn⟩
    have h5 : t 5 = 64 + 2 * n :=
        (hf _ (Or.inl (by decide))).trans (L.base _ (by decide) (by decide))
    have h6 : t 6 = 64 + 3 * n :=
        (hf _ (Or.inl (by decide))).trans (L.base _ (by decide) (by decide))
    have hP := (hf (64 + 2 * n + i) (Or.inr (by omega))).trans (hp i hi)
    have hB := (hf (64 + 3 * n + i) (Or.inr (by omega))).trans (hv i hi)
    by_cases h : i ≤ proj mask i
    · refine ⟨_, _, by
        apply Runs.seq
        · apply Runs.seq
          · ram_straight simp (disch := omega) [Val.eval, operand, dst, h5, hx, hP]
          · apply Runs.yes (by simpa [Val.eval, operand, hx] using Nat.sub_eq_zero_of_le h)
            ram_straight simp (disch := omega) [Val.eval, operand, dst, h6, hx, hB, ho, hn]
        · ram_straight simp (disch := omega) [Val.eval, operand, dst, hx], by decide, ?_⟩
      refine ⟨by simp, ⟨?_, ?_, ?_⟩⟩
      · intro z hz; unfold protectedCell at hz; simpa (disch := omega) using hf z hz
      · simp [numOnes, sum_range_succ, h]
      · rw [show numFaces mask (i + 1) = numFaces mask i + 1 by
          unfold numFaces; rw [sum_range_succ, ite_eq_left h]]
        simp
    · refine ⟨_, _, by
        apply Runs.seq
        · apply Runs.seq
          · ram_straight simp (disch := omega) [Val.eval, operand, dst, h5, hx, hP]
          · exact Runs.no (by simpa [Val.eval, operand, hx] using
              Nat.sub_ne_zero_of_lt (lt_of_not_ge h)) Runs.skip
        · ram_straight simp (disch := omega) [Val.eval, operand, dst, hx], by decide, ?_⟩
      refine ⟨by simp, ⟨?_, ?_, ?_⟩⟩
      · intro z hz; unfold protectedCell at hz; simpa (disch := omega) using hf z hz
      · simpa [numOnes, sum_range_succ, h] using ho
      · rw [show numFaces mask (i + 1) = numFaces mask i by
          unfold numFaces; rw [sum_range_succ, ite_eq_right h, add_zero]]
        simpa using hn)
  exact run.weaken le_rfl fun _ h ↦ h.2

private lemma counts_vote {m : ℕ} (s : Fin (2 ^ m)) (f : Bits m) :
    let n := 2 ^ m
    let b := fun x ↦ (parsum s n x (fun j ↦ f (maskOf m j))).val
    (if numFaces s n < 2 * numOnes s n b then (1:ZMod 2) else 0) = scannedVote s f := by
  dsimp only
  let n := 2 ^ m
  let B (j : ℕ) := parsum s n j (fun x ↦ f (maskOf m x))
  have h (j : Fin n) : (∑ x : Fin n, if proj s x = j then f (maskOf m x) else 0) = B j :=
    Fin.sum_univ_eq_sum_range (fun x ↦ if proj s x = j then f (maskOf m x) else 0) n
  let clean := univ.filter fun j : Fin n ↦ j.val ≤ proj s j
  change (if numFaces s n < 2 * numOnes s n (fun x ↦ (B x).val) then (1:ZMod 2) else 0) =
    (if clean.card < 2 * (clean.filter fun j : Fin n ↦
      (∑ x : Fin n, if proj s x = j then f (maskOf m x) else 0) = 1).card then 1 else 0)
  simp_rw [h]
  have hf : numFaces s n = (univ.filter fun j : Fin n ↦ j.val ≤ proj s j).card := by
    rw [numFaces, ← Fin.sum_univ_eq_sum_range]
    simp
  have ho : numOnes s n (fun x ↦ (B x).val) =
      ((univ.filter fun j : Fin n ↦ j.val ≤ proj s j).filter fun j : Fin n ↦ B j = 1).card := by
    rw [numOnes, ← Fin.sum_univ_eq_sum_range, filter_filter]
    have hb (j : Fin n) : (if j.val ≤ proj s j then (B j).val else 0) =
        if j.val ≤ proj s j ∧ B j = 1 then 1 else 0 := by
      rcases bit_cases (B j) with he | he <;> simp [he, show (1 : ZMod 2).val = 1 from rfl]
    simp_rw [hb]; simp
  rw [hf, ho]

-- A nonzero coefficient toggles the next residual on precisely its supermasks.
private abbrev hit (s j : ℕ) := s ≤ j - proj s j
private lemma hit_spec {m s j : ℕ} (hs : s < 2 ^ m) (hj : j < 2 ^ m) :
    hit s j ↔ maskOf m s ⊆ maskOf m j := by
  rw [hit, covers, ← map_maskOf hs, ← map_maskOf hj, Finset.map_subset_map]
private lemma rank_spec {m s : ℕ} (hs : s < 2 ^ m) : (supp s).card = (maskOf m s).card := by
  rw [← map_maskOf hs, card_map]
private lemma flip_sub (v : ZMod 2) : 1 - v.val = (v - 1).val := by revert v; decide

private lemma super_spec {q n mask} {g : ℕ → ZMod 2} (L : Layout n q) (hs : q 11 = mask)
    (hP : ∀ j < n, q (64 + 2 * n + j) = proj mask j) (hg : ∀ j < n, q (64 + n + j) = (g j).val) :
    Within (loopR 12 2 superOne) q (2 + (n * 28 + 3))
      (BankAt q (64 + n) n n (fun j ↦ (if hit mask j then g j - 1 else g j).val)) := by
  let b := 64 + n
  let d (i j : ℕ) := (if j < i ∧ hit mask j then g j - 1 else g j).val
  let I (i : ℕ) (t : Registers) := t 12 = i ∧ BankAt q b n n (d i) t
  have run := forR (idx := 12) (bound := 2) (n := n) (C := 24) (body := superOne) (s := q) I (by
    refine ⟨Function.update_self .., ⟨?_, ?_⟩⟩
    · intro z hz; unfold outside at hz; simp (disch := omega)
    · intro x hx; simpa (disch := omega) [b, d] using hg x hx)
    (fun _ _ h ↦ ⟨h.1, (h.2.frame _ (Or.inl (by decide))).trans L.size⟩) (by
    intro i hi t ⟨hx, hf, ht⟩
    have hb : 64 ≤ b := by simp [b]
    have h4 : t 4 = b := (hf _ (Or.inl (by decide))).trans
        ((L.base _ (by decide) (by decide)).trans (by simp [addr, b]))
    have h5 : t 5 = 64 + 2 * n :=
        (hf _ (Or.inl (by decide))).trans (L.base _ (by decide) (by decide))
    have hm := (hf 11 (Or.inl (by decide))).trans hs
    have hv := (hf (64 + 2 * n + i) (Or.inr ⟨by omega, Or.inr (by dsimp [b]; omega)⟩)).trans
        (hP i hi)
    have hprev : t (b + i) = (g i).val := by simpa [d] using ht i hi
    by_cases h : hit mask i
    · have hz := Nat.sub_eq_zero_of_le h
      refine ⟨_, _, by
        apply Runs.seq
        · apply Runs.seq
          · ram_straight simp (disch := omega) [Val.eval, operand, dst, h5, hx, hv]
          · apply Runs.yes (by simpa [Val.eval, operand, hm] using hz)
            ram_straight simp (disch := omega) [Val.eval, operand, dst, hx, h4, hprev]
        · ram_straight simp (disch := omega) [Val.eval, operand, dst, hx], by decide, ?_⟩
      refine ⟨by simp (disch := omega), ⟨?_, ?_⟩⟩
      · intro z hz'; unfold outside at hz'; simpa (disch := omega) using hf z hz'
      · intro x hh
        by_cases e : i = x
        · subst x; simpa (disch := omega) [d, h] using flip_sub (g i)
        · have same : x < i + 1 ↔ x < i := by omega
          simpa (disch := omega) [d, same] using ht x hh
    · have hz := Nat.sub_ne_zero_of_lt (lt_of_not_ge h)
      refine ⟨_, _, by
        apply Runs.seq
        · apply Runs.seq
          · ram_straight simp (disch := omega) [Val.eval, operand, dst, h5, hx, hv]
          · exact Runs.no (by simpa [Val.eval, operand, hm] using hz) Runs.skip
        · ram_straight simp (disch := omega) [Val.eval, operand, dst, hx], by decide, ?_⟩
      refine ⟨by simp, ⟨?_, ?_⟩⟩
      · intro z hz'; unfold outside at hz'; simpa (disch := omega) using hf z hz'
      · intro x hh
        by_cases e : i = x
        · subst x; simpa (disch := omega) [d, h] using ht i hh
        · have same : x < i + 1 ↔ x < i := by omega
          simpa (disch := omega) [d, same] using ht x hh)
  exact run.weaken le_rfl fun t ⟨_, hf, h⟩ ↦ ⟨hf, fun j hj ↦ by simpa [d, hj] using h j hj⟩

private abbrev mainKeep (n z : ℕ) := z ≤ 11 ∨ 64 ≤ z ∧ (z < 64 + 2 * n ∨ 64 + 4 * n ≤ z)
private structure Loaded (q : Registers) (mask n : ℕ) (v : ZMod 2) (t : Registers) : Prop where
  main : agree (mainKeep n) q t
  projection : ∀ j < n, t (64 + 2 * n + j) = proj mask j
  zero : t 16 - t 17 = 0 ↔ v = 0

private lemma Within.assoc {p q r s cost P} (h : Within (.seq (.seq p q) r) s cost P) :
    Within (.seq p (.seq q r)) s cost P := by
  obtain ⟨t, k, hr, hk, ht⟩ := h
  cases hr with | seq hpq hr => cases hpq with | seq hp hq =>
    exact ⟨_, _, hp.seq (hq.seq hr), by omega, ht⟩

private lemma load_vote {m s} {q : Registers} (T : Tables (2 ^ m) q) (H : q 11 = s) (hs : s < 2 ^ m)
    (f : Bits m) (cur : ∀ j < 2 ^ m, q (64 + j) = (f (maskOf m j)).val) {A P}
    (handle : ∀ t, Loaded q s (2 ^ m) (vote f (maskOf m s)) t → Within actVote t A P) :
    Within voteMask q (160 * 2 ^ m + A) P := by
  let n := 2 ^ m
  let F (j : ℕ) := f (maskOf m j)
  let B (x : ℕ) := (parsum s n x F).val
  have hn : 0 < n := by dsimp [n]; positivity
  apply Within.weaken (a :=
      61 * n + ((2 + (n * 12 + 3)) + ((2 + (n * 29 + 3)) + ((4 + (2 + (n * 27 + 3))) + (3 + A)))))
    (P := P) (hp := fun _ h ↦ h)
  · apply (projection_spec T H hs).seq
    intro u hp
    have Lu := T.toLayout.low fun z hz ↦ hp.keep z (Or.inl (by omega))
    apply (zero_spec Lu).seq
    intro t hz
    have Lt := Lu.low fun z hi ↦ hz.frame z (Or.inl (by omega))
    have tp (j : ℕ) (hj : j < n) : t (64 + 2 * n + j) = proj s j :=
      (hz.frame _ (Or.inr ⟨by omega, Or.inl (by omega)⟩)).trans (hp.data j hj)
    have tf (j : ℕ) (hj : j < n) : t (64 + j) = (F j).val :=
      (hz.frame _ (Or.inr ⟨by omega, Or.inl (by omega)⟩)).trans <|
        (hp.keep _ (Or.inr ⟨by omega, Or.inl (by omega)⟩)).trans (cur j hj)
    apply (scatter_spec Lt tf tp hz.cells).seq
    intro v hv
    have Lv := Lt.low fun z hi ↦ hv.frame z (Or.inl (by omega))
    have vp (j : ℕ) (hj : j < n) : v (64 + 2 * n + j) = proj s j :=
      (hv.frame _ (Or.inr ⟨by omega, Or.inl (by omega)⟩)).trans (tp j hj)
    apply Within.assoc
    apply (totals_spec Lv vp hv.cells).seq
    intro a ha
    have ready : Within (twiceR 16) a 3 (Loaded q s n (vote f (maskOf m s))) := by
      refine ⟨_, _, Runs.put, le_rfl, ⟨?_, ?_, ?_⟩⟩
      · intro z h
        unfold mainKeep at h
        have HP : projKeep n z := by unfold projKeep; omega
        have HB : outside (64 + 3 * n) n z := by unfold outside; omega
        have HA : protectedCell z := by unfold protectedCell; omega
        simpa (disch := omega) [dst] using
          (ha.kept z HA).trans ((hv.frame z HB).trans ((hz.frame z HB).trans (hp.keep z HP)))
      · intro j hj
        simpa (disch := omega) [dst] using (ha.kept _ (Or.inr (by omega))).trans (vp j hj)
      · simp only [dst, ramDestIndex, Function.update_self,
          Function.update_of_ne (by decide : 17 ≠ 16), Val.eval, operand, ramResolve, ha.ones,
          ha.faces]
        have h := (counts_vote (⟨s, hs⟩ : Fin (2 ^ m)) f).trans
            (scannedVote_spec (⟨s, hs⟩ : Fin (2 ^ m)) f)
        change (if numFaces s n < 2 * numOnes s n B then (1:ZMod 2) else 0) =
            vote f (maskOf m s) at h
        change numOnes s n B + numOnes s n B - numFaces s n = 0 ↔ _
        rw [← h]
        split_ifs <;> simp_all only [one_ne_zero, iff_false, iff_true] <;> omega
    exact ready.seq handle
  · change _ ≤ 160 * n + A
    omega

private structure Words (n : ℕ) (f a g : ℕ → ZMod 2) (s : Registers) : Prop extends Tables n s where
  current : ∀ j < n, s (64 + j) = (f j).val
  coeff : ∀ j < n, s (64 + 6 * n + j) = (a j).val
  next : ∀ j < n, s (64 + n + j) = (g j).val

private lemma Tables.main {n} {s t : Registers} (h : Tables n s)
    (hf : agree (mainKeep n) s t) : Tables n t := by
  exact ⟨h.toLayout.low (fun z hz ↦ hf z (Or.inl (by omega))),
    fun j hj ↦ (hf _ (Or.inr ⟨by omega, Or.inr (by omega)⟩)).trans (h.half j hj),
    fun j hj ↦ (hf _ (Or.inr ⟨by omega, Or.inr (by omega)⟩)).trans (h.pop j hj)⟩

private lemma Words.main {n f a g} {s t : Registers} (h : Words n f a g s)
    (hf : agree (mainKeep n) s t)
    : Words n f a g t := by
  exact ⟨h.toTables.main hf, fun j hj ↦ (hf _ (Or.inr ⟨by omega, Or.inl (by omega)⟩)).trans
      (h.current j hj),
    fun j hj ↦ (hf _ (Or.inr ⟨by omega, Or.inr (by omega)⟩)).trans (h.coeff j hj),
    fun j hj ↦ (hf _ (Or.inr ⟨by omega, Or.inl (by omega)⟩)).trans (h.next j hj)⟩

private lemma Within.ifNo {v yes no s} {A P} (h : v.eval s ≠ 0) (k : Within no s A P) :
    Within (.ifZ v yes no) s (v.code.length + 1 + A + 1) P := by
  obtain ⟨t, c, hr, hc, ht⟩ := k
  exact ⟨t, _, Runs.no h hr, by omega, ht⟩

private lemma yesVote {n mask} {f a g} {s : Registers} (S : Words n f a g s) (hm : s 11 = mask)
    (hs : mask < n) (hp : ∀ j < n, s (64 + 2 * n + j) = proj mask j) :
    Within (.seq (writeR 9 11 (imm 1)) (loopR 12 2 superOne)) s (5 + (2 + (n * 28 + 3)))
      (fun t ↦ t 10 = s 10 ∧ t 11 = s 11 ∧
        Words n f (Function.update a mask 1) (fun j ↦ if hit mask j then g j - 1 else g j) t) := by
  let b := 64 + 6 * n
  have h9 : s 9 = b := S.base _ (by decide) (by decide)
  let keep (z : ℕ) := z ≠ 29 ∧ z ≠ b + mask
  have wr : Within (writeR 9 11 (imm 1)) s 5 (fun t ↦ agree keep s t ∧ t (b + mask) = 1) := by
    refine ⟨_, _, by ram_straight simp [Val.eval, operand, dst, hm, h9], by decide, ?_, by simp⟩
    intro z ⟨hz, hz'⟩; simp [hz, hz']
  apply wr.seq
  intro u ⟨hf, hbit⟩
  have hlow (z : ℕ) (hz : z ≤ 11) : u z = s z := hf z (by dsimp [keep, b]; omega)
  have Lu := S.toLayout.low fun z hz ↦ hlow z (by omega)
  have hproj (j : ℕ) (hj : j < n) :=
      (hf (64 + 2 * n + j) (by dsimp [keep, b]; omega)).trans (hp j hj)
  have hnext (j : ℕ) (hj : j < n) :=
      (hf (64 + n + j) (by dsimp [keep, b]; omega)).trans (S.next j hj)
  apply (super_spec Lu ((hlow _ (by decide)).trans hm) hproj hnext).weaken le_rfl
  intro t hv
  have low (z : ℕ) (hz : z ≤ 11) := (hv.frame z (Or.inl hz)).trans (hlow z hz)
  have same (z : ℕ) (hz : 64 ≤ z) (h₁ : z < 64 + n ∨ 64 + 2 * n ≤ z) (hz' : z ≠ b + mask) :=
    (hv.frame z (Or.inr ⟨hz, by omega⟩)).trans (hf z ⟨by omega, hz'⟩)
  refine ⟨low _ (by decide), low _
      (by decide), ⟨⟨S.toLayout.low (fun z hz ↦ low z (by omega)), ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · intro j hj; exact (same _ (by omega) (by omega) (by dsimp [b]; omega)).trans (S.half j hj)
  · intro j hj; exact (same _ (by omega) (by omega) (by dsimp [b]; omega)).trans (S.pop j hj)
  · intro j hj; exact (same _ (by omega) (by omega) (by dsimp [b]; omega)).trans (S.current j hj)
  · intro j hj
    by_cases he : j = mask
    · subst j; simpa [b, show (1 : ZMod 2).val = 1 from rfl] using
        (hv.frame (b + mask) (Or.inr ⟨by dsimp [b]; omega, Or.inr (by dsimp [b]; omega)⟩)).trans
            hbit
    · simpa [Function.update_of_ne he] using (same _ (by omega) (by omega)
        (by dsimp [b]; omega)).trans (S.coeff j hj)
  · exact hv.cells

private lemma voteMask_spec {m mask} {q : Registers} (f : Bits m) (a g : ℕ → ZMod 2)
    (W : Words (2 ^ m) (fun j ↦ f (maskOf m j)) a g q) (hm : q 11 = mask) (hs : mask < 2 ^ m)
    (hzero : a mask = 0) : let v := vote f (maskOf m mask)
    Within voteMask q (220 * 2 ^ m) (fun t ↦ t 10 = q 10 ∧ t 11 = q 11 ∧
      Words (2 ^ m) (fun j ↦ f (maskOf m j)) (Function.update a mask v)
        (fun j ↦ if hit mask j then g j - v else g j) t) := by
  dsimp only
  let n := 2 ^ m
  have hn : 0 < n := by dsimp [n]; positivity
  let v := vote f (maskOf m mask)
  apply Within.weaken (a := 160 * n + 60 * n) (hp := fun _ h ↦ h)
  · apply load_vote W.toTables hm hs f W.current
    intro s L
    have W' := W.main L.main
    have hmask := (L.main _ (Or.inl (by decide : 11 ≤ 11))).trans hm
    have he10 := L.main 10 (Or.inl (by decide))
    have he11 := L.main 11 (Or.inl (by decide))
    rcases bit_cases (vote f (maskOf m mask)) with hv | hv
    · have hz := L.zero.mpr hv
      refine ⟨_, _, Runs.yes hz Runs.skip, ?_, he10, he11, ?_⟩
      · change 2 + 1 + 0 ≤ 60 * n; omega
      · rw [hv, ← hzero, Function.update_eq_self, hzero]
        simpa only [sub_zero, ite_self] using W'
    · have hz : s 16 - s 17 ≠ 0 := fun h ↦ one_ne_zero (hv.symm.trans (L.zero.mp h))
      apply (Within.ifNo (v := .sub (reg 16) (reg 17)) (yes := .skip) hz
        (yesVote W' hmask hs L.projection)).weaken
      · change 2 + 1 + (5 + (2 + (n * 28 + 3))) + 1 ≤ 60 * n; omega
      · rintro t ⟨h10, h11, hW⟩
        rw [hv]
        exact ⟨h10.trans he10, h11.trans he11, hW⟩
  · change _ ≤ 220 * n; omega

-- Earlier masks in a layer affect the next residual, not the votes being taken.
private lemma Words.changeData {n f a g f' a' g' s} (W : Words n f a g s)
    (h₁ : ∀ j < n, f j = f' j) (h₂ : ∀ j < n, a j = a' j) (h₃ : ∀ j < n, g j = g' j) :
    Words n f' a' g' s := ⟨W.toTables, fun j h ↦ h₁ j h ▸ W.current j h,
      fun j h ↦ h₂ j h ▸ W.coeff j h, fun j h ↦ h₃ j h ▸ W.next j h⟩

private noncomputable def maskIndex {m} (S : Cube m) : Fin (2 ^ m) := (maskEquiv m).symm S
private lemma index_of {m j : ℕ} (hj : j < 2 ^ m) : (maskIndex (maskOf m j)).val = j :=
  congrArg Fin.val ((maskEquiv m).symm_apply_apply (⟨j, hj⟩ : Fin (2 ^ m)))
private lemma index_eq {m i : ℕ} (hi : i < 2 ^ m) {X : Cube m} :
    (maskIndex X).val = i ↔ X = maskOf m i := by
  calc (maskIndex X).val = i ↔ (maskIndex X).val = (maskIndex (maskOf m i)).val := by rw
      [index_of hi]
       _ ↔ _ := Fin.val_inj.trans (maskEquiv m).symm.injective.eq_iff

private noncomputable def partLayer {m : ℕ} (w a : Bits m) (k i : ℕ) (S : Cube m) :=
  if (maskIndex S).val < i then layer w a k S else a S
private lemma part_zero {m} (w a : Bits m) (k : ℕ) : partLayer w a k 0 =
    a := by funext S; simp [partLayer]
private lemma part_full {m} (w a : Bits m) (k : ℕ) : partLayer w a k (2 ^ m) = layer w a k := by
  funext S; simp [partLayer, (maskIndex S).isLt]
private lemma part_at {m k i} (w a : Bits m) (hi : i < 2 ^ m) : partLayer w a k i (maskOf m i) =
    a (maskOf m i) := by
  simp [partLayer, index_of hi]
private lemma part_step {m k i} (w a : Bits m) (hi : i < 2 ^ m) :
    partLayer w a k (i + 1) =
        Function.update (partLayer w a k i) (maskOf m i) (layer w a k (maskOf m i)) := by
  funext X
  by_cases h : (maskIndex X).val = i
  · obtain rfl := (index_eq hi).mp h
    simp [partLayer, index_of hi]
  · have hx := mt (index_eq hi).mpr h
    have hcmp : (maskIndex X).val < i + 1 ↔ (maskIndex X).val < i := by omega
    simp [Function.update_of_ne hx, partLayer, hcmp]
private lemma ev_change {m} (a : Bits m) (S X : Cube m) (v : ZMod 2) :
    ev (Function.update a S v) X = ev a X + (if S ⊆ X then v - a S else 0) := by
  have he (T : Cube m) : Function.update a S v T = a T + (if S = T then v - a S else 0) := by
    by_cases h : S = T
    · subst T; simp
    · simp [h, Function.update_of_ne (Ne.symm h)]
  simp only [ev, he, sum_add_distrib]
  simp

private abbrev residual {m : ℕ} (w a : Bits m) (X : Cube m) := w X - ev a X
private structure ScanI {m : ℕ} (w a : Bits m) (k i : ℕ) (s : Registers) : Prop extends
    Words (2 ^ m) (fun j ↦ residual w a (maskOf m j))
      (fun j ↦ partLayer w a k i (maskOf m j))
          (fun j ↦ residual w (partLayer w a k i) (maskOf m j)) s where
  pos : s 11 = i
  degree : s 10 = k + 1

private lemma checkDegree {q : Registers} {c : Cmd} {A P}
    (h : Within (if q 10 = q 21 then c else .skip) q A P) :
    Within (.ifZ (.sub (reg 10) (reg 21)) (.ifZ (.sub (reg 21) (reg 10)) c .skip) .skip) q
        (A + 8) P := by
  by_cases he : q 10 = q 21
  · rw [ite_eq_left he] at h
    obtain ⟨t, j, hj, hj', ht⟩ := h
    refine ⟨t, _, Runs.yes (by simp [Val.eval, operand, he]) (Runs.yes
        (by simp [Val.eval, operand, he]) hj), ?_, ht⟩
    change 2 + 1 + (2 + 1 + j) ≤ A + 8; omega
  · rw [ite_eq_right he] at h
    obtain ⟨t, j, hj, hj', ht⟩ := h
    by_cases h' : q 10 ≤ q 21
    · refine ⟨t, _, Runs.yes (by simpa [Val.eval, operand] using Nat.sub_eq_zero_of_le h')
        (Runs.no (by simp [Val.eval, operand]; omega) hj), ?_, ht⟩
      change 2 + 1 + (2 + 1 + j + 1) ≤ A + 8; omega
    · refine ⟨t, _, Runs.no (by simp [Val.eval, operand]; omega) hj, ?_, ht⟩
      change 2 + 1 + j + 1 ≤ A + 8; omega

private lemma eq_mask_iff {m i j : ℕ} (hi : i < 2 ^ m)
    (hj : j < 2 ^ m) : maskOf m j = maskOf m i ↔ j = i := by
  constructor
  · intro h; simpa only [index_of hi, index_of hj] using congrArg (fun S ↦ (maskIndex S).val) h
  · rintro rfl; rfl
private abbrev stagedWords {m : ℕ} (w a : Bits m) (k j : ℕ) (s : Registers) :=
  Words (2 ^ m) (fun x ↦ residual w a (maskOf m x))
    (fun x ↦ partLayer w a k j (maskOf m x)) (fun x ↦ residual w (partLayer w a k j) (maskOf m x)) s

private lemma vote_or_skip {m k i : ℕ} {w a : Bits m} {q : Registers} (S : ScanI w a k i q)
    (hi : i < 2 ^ m) (hz : ∀ X : Cube m, X.card ≤ k → a X = 0) :
    Within (if (supp i).card = k then voteMask else .skip) q
      (if (supp i).card = k then 220 * 2 ^ m else 0)
      (fun t ↦ t 10 = k + 1 ∧ t 11 = i ∧ stagedWords w a k (i + 1) t) := by
  let X := maskOf m i
  let f := residual w a
  by_cases hk : (supp i).card = k
  · have hcard : X.card = k := (rank_spec hi).symm.trans hk
    have h0 : a X = 0 := hz X hcard.le
    have he : layer w a k X = vote f X := ite_eq_left hcard
    simp only [ite_eq_left hk]
    apply (voteMask_spec f _ _ S.toWords S.pos hi (by rw [part_at _ _ hi]; exact h0)).weaken le_rfl
    rintro t ⟨h₁, h₂, W⟩
    refine ⟨h₁.trans S.degree, h₂.trans S.pos, W.changeData (fun _ _ ↦ rfl) ?_ ?_⟩
    · intro j hj
      rw [part_step w a hi]
      by_cases h : j = i
      · subst j; simpa only [Function.update_self] using he.symm
      · have h' := mt (eq_mask_iff hi hj).mp h
        simp only [Function.update_of_ne h, Function.update_of_ne h']
    · intro j hj
      change (if hit i j then residual w (partLayer w a k i) (maskOf m j) - vote f X else _) =
        w (maskOf m j) - ev (partLayer w a k (i + 1)) (maskOf m j)
      rw [part_step w a hi, ev_change, part_at w a hi]
      simp only [← hit_spec hi hj]
      change _ = _ - (_ + if hit i j then layer w a k X - a X else 0)
      rw [he, h0, sub_zero]
      split_ifs <;> unfold residual <;> abel
  · have hcard : X.card ≠ k := fun h ↦ hk ((rank_spec hi).trans h)
    have he : partLayer w a k (i + 1) = partLayer w a k i := by
      rw [part_step w a hi]
      change Function.update (partLayer w a k i) X (layer w a k X) = partLayer w a k i
      have he' : layer w a k X = partLayer w a k i X :=
          (ite_eq_right hcard).trans (part_at w a hi).symm
      rw [he', Function.update_eq_self]
    simp only [ite_eq_right hk]
    exact ⟨q, 0, Runs.skip, le_rfl, S.degree, S.pos, by simpa only [stagedWords, he] using
        S.toWords⟩

private lemma Words.scratch {n f a g s} (h : Words n f a g s) {z v : ℕ} (hlo : 10 ≤ z)
    (hhi : z < 64) :
    Words n f a g (Function.update s z v) := by
  refine ⟨⟨h.toLayout.low (fun j hj ↦ Function.update_of_ne (by omega) ..), ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j hj; simpa (disch := omega) using h.half j hj
  · intro j hj; simpa (disch := omega) using h.pop j hj
  · intro j hj; simpa (disch := omega) using h.current j hj
  · intro j hj; simpa (disch := omega) using h.coeff j hj
  · intro j hj; simpa (disch := omega) using h.next j hj

private lemma scan_one {m k i : ℕ} {w a : Bits m} {q : Registers} (S : ScanI w a k i q)
    (hi : i < 2 ^ m) (hz : ∀ X : Cube m, X.card ≤ k → a X = 0) :
    Within (.seq maskAtDegree (incR 11)) q (19 + if (supp i).card = k then 220 * 2 ^ m else 0)
      (ScanI w a k (i + 1)) := by
  let n := 2 ^ m
  let A := if (supp i).card = k then 220 * n else 0
  have h8 : q 8 = 64 + 5 * n := S.base _ (by decide) (by decide)
  have hv : q (64 + 5 * n + i) = (supp i).card := S.pop i hi
  have hp := S.pos
  let Q (u : Registers) := u 10 = k + 1 ∧ u 11 = i ∧ stagedWords w a k (i + 1) u
  have head : Within (block [readR 21 8 11, incR 21]) q 8
      (fun t ↦ agree protectedCell q t ∧ t 21 = (supp i).card + 1) := by
    refine ⟨_, _, by ram_straight simp (disch :=
        omega) [Val.eval, operand, dst, h8, hp, hv], by decide, ?_, rfl⟩
    intro z h; unfold protectedCell at h; simp (disch := omega)
  have mask : Within maskAtDegree q (8 + (A + 8)) Q := by
    apply head.seq
    rintro u ⟨hf, h21⟩
    have hw := S.toWords.main fun z h ↦ hf z (by unfold mainKeep at h; unfold protectedCell; omega)
    have hd := (hf 10 (Or.inl (by decide))).trans S.degree
    have hu : ScanI w a k i u := ⟨hw, (hf 11 (Or.inl (by decide))).trans hp, hd⟩
    apply checkDegree
    simp only [hd, h21, show k + 1 = (supp i).card + 1 ↔ (supp i).card = k by omega]
    exact vote_or_skip hu hi hz
  apply Within.weaken (a := (8 + (A + 8)) + 3) (hp := fun _ h ↦ h)
  · apply mask.seq
    rintro u ⟨hd, hu, hW⟩
    refine ⟨_, _, Runs.put, le_rfl, ⟨?_, ?_, ?_⟩⟩
    · exact hW.scratch (z := 11) (by decide) (by decide)
    · simp [dst, Val.eval, operand, hu]
    · simpa [dst] using hd
  · change _ ≤ 19 + A; omega

private abbrev activeMasks (n k : ℕ) := ((range n).filter (fun i ↦ (supp i).card = k)).card
private lemma scan_all {m k : ℕ} {w a : Bits m} {s : Registers} (S : StartLayer m w a (k + 1) s)
    (hz : ∀ X : Cube m, X.card ≤ k → a X = 0) : let n := 2 ^ m
    Within (loopR 11 2 maskAtDegree) s (28 * n + 220 * n * activeMasks n k) (ScanI w a k n) := by
  let n := 2 ^ m
  let I := ScanI w a k
  let cost (i : ℕ) := 19 + if (supp i).card = k then 220 * n else 0
  let F (j : ℕ) := ∑ i ∈ range j, (23 + if (supp i).card = k then 220 * n else 0)
  have hn : 0 < n := by dsimp [n]; positivity
  have W : stagedWords w a k 0 s := by
    simp only [stagedWords, part_zero]
    exact ⟨S.toTables, S.cur, S.coeff, S.next⟩
  have start : Within (copyR 11 (imm 0)) s 2 (I 0) := by
    exact ⟨_, _, Runs.put, le_rfl, ⟨W.scratch (z := 11) (by decide)
        (by decide), rfl, by simpa [dst] using S.degree⟩⟩
  apply Within.weaken (a := 2 + ((F n - F 0) + 3)) (P := I n) (hp := fun _ h ↦ h)
  · apply start.seq
    intro u hu
    exact Within.loopCost I F cost (by
      intro i hi
      change F i + (2 + 1 + cost i + 1) ≤ F (i + 1)
      dsimp only [F]
      rw [sum_range_succ]
      change F i + (2 + 1 + cost i + 1) ≤ F i + _
      dsimp only [cost]; omega) (by
      intro i hi t hI
      exact ⟨by simpa [Val.eval, operand, hI.size, hI.pos] using Nat.sub_ne_zero_of_lt hi,
        scan_one hI hi hz⟩) (by
      intro t hI; simp [Val.eval, operand, hI.size, hI.pos, n]) (Nat.zero_le n) hu
  · have hF : F n = n * 23 + activeMasks n k * (220 * n) := by
      dsimp only [F]
      rw [sum_add_distrib, ← sum_filter]
      simp [activeMasks]
    rw [hF, Nat.mul_comm (activeMasks n k) (220 * n)]
    change 2 + (_ - F 0 + 3) ≤ 28 * n + 220 * n * activeMasks n k
    omega

private lemma run_layer_spec {m k : ℕ} {w a : Bits m} {s : Registers}
    (S : StartLayer m w a (k + 1) s)
    (hz : ∀ X : Cube m, X.card ≤ k → a X = 0) : let n := 2 ^ m
    Within runLayer s (56 * n + 220 * n * activeMasks n k) (StartLayer m w (layer w a k) k) := by
  let n := 2 ^ m
  have hn : 0 < n := by dsimp [n]; positivity
  apply Within.weaken (a := (28 * n + 220 * n * activeMasks n k) + ((2 + (n * 17 + 3)) + 3)) (hp :=
      fun _ h ↦ h)
  · apply (scan_all S hz).seq
    intro u H
    have h3 : u 3 = 64 := (H.base _ (by decide) (by decide)).trans (by simp [addr])
    have h4 : u 4 = 64 + n := (H.base _ (by decide) (by decide)).trans (by simp [addr, n])
    apply (copy_bank H.toLayout (src := 4) (dest := 3) (by decide) (by decide) (by decide)
        (by decide)
      (Or.inr (by omega))).seq
    intro t HC
    have lo (z : ℕ) (hz : z < 12) := HC.kept z (by unfold savedCopy; omega) (Or.inl (by omega))
    have hd := (lo 10 (by decide)).trans H.degree
    have eqf := part_full w a k
    have hcur (j : ℕ) (hj : j < n) := HC.data j hj
    simp only [h3, h4] at hcur
    refine ⟨_, _, Runs.put, le_rfl, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
    · apply H.toLayout.low
      intro z hz; simpa (disch := omega) [dst] using lo z (by omega)
    · intro j hj
      have := HC.kept (64 + 4 * n + j) (by unfold savedCopy; omega) (by omega)
      simpa (disch := omega) [dst, n] using this.trans (H.half j hj)
    · intro j hj
      have := HC.kept (64 + 5 * n + j) (by unfold savedCopy; omega) (by omega)
      simpa (disch := omega) [dst, n] using this.trans (H.pop j hj)
    · simp [Val.eval, dst, operand, hd]
    · intro j hj
      have := HC.kept (64 + 6 * n + j) (by unfold savedCopy; omega) (by omega)
      simpa (disch := omega) [dst, eqf, n] using this.trans (H.coeff j hj)
    · intro j hj
      simpa (disch := omega) [dst, residual, eqf, n] using (hcur j hj).trans (H.next j hj)
    · intro j hj
      have := HC.kept (64 + n + j) (by unfold savedCopy; omega) (by omega)
      simpa (disch := omega) [dst, residual, eqf, n] using this.trans (H.next j hj)
  · change _ ≤ 56 * n + 220 * n * activeMasks n k; omega

-- Each mask incurs the cost of a vote in at most one degree.
private abbrev layerBudget (n k : ℕ) := ∑ l ∈ range k, (64 * n + 220 * n * activeMasks n l)
private lemma run_layers {m : ℕ} (w : Bits m) (k : ℕ) (a : Bits m) (s : Registers)
    (S : StartLayer m w a k s) (hz : ∀ X : Cube m, X.card < k → a X = 0) :
    Within layers s (2 + layerBudget (2 ^ m) k)
        (StartLayer m w ((List.range k).reverse.foldl (layer w) a) 0) := by
  have hn : 0 < 2 ^ m := by positivity
  induction k generalizing a s with
  | zero => exact ⟨s, _, Runs.stop
      (by simpa [Val.eval, operand] using S.degree), by simp [layerBudget, Val.code], S⟩
  | succ k ih =>
    obtain ⟨t, c, hr, hc, ht⟩ := run_layer_spec S (fun X hX ↦ hz X (by omega))
    have hzero (X : Cube m) (hX : X.card < k) : layer w a k X = 0 := by
      simp [layer, Nat.ne_of_lt hX, hz X (by omega)]
    obtain ⟨v, j, hj, hj', hv⟩ := ih _ t ht hzero
    refine ⟨v, _, Runs.again (by simp [Val.eval, operand, S.degree]) hr hj, ?_, ?_⟩
    · change 1 + 1 + c + 1 + j ≤ 2 + layerBudget (2 ^ m) (k + 1)
      simp only [layerBudget, sum_range_succ] at hj' ⊢
      omega
    · simpa only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, List.foldl_cons] using hv

private def inputWord (m r : ℕ) (w : Bits m) :=
    m :: r :: List.ofFn (fun j : Fin (2 ^ m) ↦ (w (maskOf m j)).val)
private lemma input_bits {m r} (w : Bits m) {j : ℕ} (hj : j < 2 ^ m) :
    (ramInit (inputWord m r w)).regs (j + 2) = (w (maskOf m j)).val := by
  let l := List.ofFn (fun j : Fin (2 ^ m) ↦ (w (maskOf m j)).val)
  change l.getD j 0 = _
  rw [List.getD_eq_getElem _ _ (by simpa [l] using hj)]
  simp [l]

private lemma start_input {m r : ℕ} (w : Bits m) (hr : r < m) :
    Within relocate (ramInit (inputWord m r w)).regs (48 * 2 ^ m) (fun t ↦
      t 0 = m ∧ Prepared (2 ^ m) r (fun j ↦ (w (maskOf m j)).val) t) := by
  let n := 2 ^ m
  let s := (ramInit (inputWord m r w)).regs
  have hn : 2 ≤ n := (show 2 ^ 1 ≤ 2 ^ m from Nat.pow_le_pow_right (by decide) (by omega))
  have hh : s 0 = m := rfl
  have bit (j : ℕ) (hj : j < n) : s (j + 2) ≤ 1 := by
    change (ramInit _).regs _ ≤ _
    rw [input_bits w hj]; exact Nat.le_of_lt_succ (ZMod.val_lt _)
  apply (relocate_spec s (n := n) rfl hn (bit 0 (by omega)) (bit 1 (by omega))).weaken
  · have hm : m < n := Nat.lt_two_pow_self
    rw [hh]; change _ ≤ 48 * n; omega
  · intro t H
    refine ⟨(H.header _ (by decide)).trans hh, ⟨H.header _
        (by decide), fun j hj ↦ (H.word j hj).trans (input_bits w hj), ?_⟩⟩
    intro z hz
    rw [H.far z (by omega)]
    change (inputWord m r w).getD z 0 = 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr (by simp [inputWord]; omega)]
    rfl

private lemma verifiedCore : CoreSpec 512 := by
  intro m r hr w
  let n := 2 ^ m
  have hn : 2 ≤ n := (show 2 ^ 1 ≤ 2 ^ m from Nat.pow_le_pow_right (by decide) (by omega))
  let D := majorityLogicDecode r w
  let P (t : Registers) := t 2 = n ∧ n < t 9 ∧ 30 ≤ t 9 ∧
      ∀ j < n, t (t 9 + j) = (D (maskOf m j)).val
  change Within coreCode (ramInit (inputWord m r w)).regs (512 * n ^ 2) P
  have bound : layerBudget n (r + 1) ≤ (64 + 220) * n ^ 2 := operation_bound m r 64 220 hr
  apply Within.weaken (a := 48 * n + (110 * n + ((2 + layerBudget n (r + 1)) + 0))) (P := P) (hp :=
      fun _ h ↦ h)
  · apply (start_input w hr).seq
    rintro t ⟨hm, ht⟩
    apply (init_spec hm hr ht).seq
    intro u hu
    apply (run_layers w (r + 1) (fun _ ↦ 0) u hu (fun _ _ ↦ rfl)).seq
    intro v hv
    have h9 : v 9 = 64 + 6 * n := hv.base _ (by decide) (by decide)
    have he : (List.range (r + 1)).reverse.foldl (layer w) (fun _ ↦ 0) = D := by
      unfold D majorityLogicDecode
      rfl
    refine ⟨v, 0, Runs.skip, le_rfl, hv.size, by omega, by omega, ?_⟩
    intro j hj
    simpa only [h9, ← he, n] using hv.coeff j hj
  · have : n ≤ n ^ 2 := by nlinarith
    omega


/-- **Majority-logic decoding up to half the binary Reed–Muller distance.** Let $0\le r<m$,
$n=2^m$ and $d=2^{m-r}$. The binary Reed–Muller code of order $r$ has minimum distance $d$.
From a received evaluation table with fewer than $d/2$ erroneous entries, the decoder recovers
all coefficients of the transmitted squarefree polynomial. It has a uniform $O(n^2)$-time
implementation: one unit-cost random-access program, with a constant independent of $m,r$ and
the received table, halts within this bound and returns the majority-logic coefficients.
Input consists of $m,r$ and the received bits; input points and output monomials are ordered by
binary mask, with coordinate zero the least significant bit. Ties in the majority vote are set
to zero; correctness inside the stated radius does not require a tie rule.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), draft dated August 26, 2025, §13.2.2, Theorem 13.2.6, p. 280, and Algorithm 13.2.1 with Lemma 13.2.5, pp. 279–280; the uniform random-access-machine formulation of the time bound is this statement's. -/
theorem majorityLogicDecoding :
    ∃ (program : List RAMInstr) (C : ℕ), ∀ (m r : ℕ), r < m →
      let n := 2 ^ m
      let d := 2 ^ (m - r)
      let mask := fun j : Fin n ↦ Finset.univ.filter fun i : Fin m ↦ j.val.testBit i.val
      (code (ZMod 2) (Fin m) r).minDist = (d : ℕ∞) ∧
      ∀ w : Finset (Fin m) → ZMod 2,
        let a := majorityLogicDecode r w
        let input := m :: r :: List.ofFn (fun j : Fin n ↦ (w (mask j)).val)
        let out := ramExecN program (C * n ^ 2) (ramInit input)
        (program.length ≤ out.pc ∧ ∀ j : Fin n, out.regs j = (a (mask j)).val) ∧
          ∀ b : Finset (Fin m) → ZMod 2, (∀ S, r < S.card → b S = 0) →
            2 * hammingDist w (fun X ↦ ∑ S ∈ X.powerset, b S) < d → a = b := by
  refine ⟨decoderProgram, 512 + 35, ?_⟩
  intro m r hr
  refine ⟨(binary_parameters m r hr.le).2.2.2, ?_⟩
  intro w
  refine ⟨finish_core verifiedCore hr w, ?_⟩
  intro b hb he
  apply recover_coefficients w b hb
  exact_mod_cast he

end Cslib.CodingTheory.ReedMuller
