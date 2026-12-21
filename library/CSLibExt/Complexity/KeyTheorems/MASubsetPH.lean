/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Adleman
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Card.Arithmetic

/-!
# MA is contained in PH

For a fixed Merlin witness, repeat the verifier and take a majority. A yes-instance
has a short list of XOR translates of the amplified acceptance set that covers
every random tape. On a no-instance, the amplified acceptance set is too small
for that many translates to cover. One final universal block checks the widths of
the framed trials supplied in the certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.MASubsetPH

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory
open BitstringEncoding
open scoped BigOperators

private abbrev Bits := List Bool
private abbrev Verifier := Bits × Bits × Bits → Bool
private abbrev Coins (n : ℕ) := Fin n → Bool

private def votes {α : Type} {k : ℕ} (f : α → Bool) (r : Fin k → α) : ℕ :=
  (Finset.univ.filter fun i => f (r i) = true).card

-- A weighted count of the independent trials gives both error bounds.
private theorem tailBound {α : Type} [Fintype α] (f : α → Bool) (s : ℕ)
    (hf : 3 * {a | f a = true}.ncard ≤ Fintype.card α) :
    2 ^ s * {r : Fin (12 * s) → α | 6 * s ≤ votes f r}.ncard ≤
      Fintype.card α ^ (12 * s) := by
  classical
  let N := Fintype.card α
  let A : Set α := {a | f a = true}
  let B : Set (Fin (12 * s) → α) := {r | 6 * s ≤ votes f r}
  let weight (a : α) : ℕ := 1 + if f a = true then 1 else 0
  have hsum : ∑ a, weight a = N + A.ncard := by
    simp only [weight, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_univ, Finset.sum_boole, N]
    rw [Set.ncard_eq_toFinset_card A]
    exact congrArg (N + ·) (congrArg Finset.card (by ext a; simp [A]))
  have hprod (r : Fin (12 * s) → α) : ∏ i, weight (r i) = 2 ^ votes f r := by
    have he (i : Fin (12 * s)) : weight (r i) = if f (r i) = true then 2 else 1 := by
      simp only [weight]
      split <;> rfl
    simp [he, votes, ← Finset.prod_filter]
  have hmoment : (N + A.ncard) ^ (12 * s) = ∑ r : Fin (12 * s) → α, 2 ^ votes f r := by
    rw [← hsum, Finset.sum_pow']
    simp [hprod]
  have hmarkov : B.ncard * 2 ^ (6 * s) ≤ (N + A.ncard) ^ (12 * s) := by
    rw [hmoment]
    calc
      _ = ∑ _r ∈ B.toFinset, 2 ^ (6 * s) := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul, ← Set.ncard_eq_toFinset_card']
      _ ≤ ∑ r ∈ B.toFinset, 2 ^ votes f r := by
        gcongr with r hr
        exact (Set.mem_toFinset.mp hr : r ∈ B)
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hmul : 3 * (N + A.ncard) ≤ 4 * N := by change 3 * A.ncard ≤ N at hf; omega
  have h₁ : B.ncard * (2 ^ (6 * s) * 3 ^ (12 * s)) ≤ (4 * N) ^ (12 * s) := by
    calc
      _ = B.ncard * 2 ^ (6 * s) * 3 ^ (12 * s) := by ring
      _ ≤ (N + A.ncard) ^ (12 * s) * 3 ^ (12 * s) := Nat.mul_le_mul_right _ hmarkov
      _ ≤ _ := by rw [← mul_pow, mul_comm (N + A.ncard)]; exact Nat.pow_le_pow_left hmul _
  have h₂ : 2 ^ s * (4 * N) ^ (12 * s) ≤
      (2 ^ (6 * s) * 3 ^ (12 * s)) * N ^ (12 * s) := by
    rw [mul_pow, ← mul_assoc, pow_mul 4, pow_mul 2 6, pow_mul 3, ← mul_pow, ← mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 * 4 ^ 12 ≤ 2 ^ 6 * 3 ^ 12) _)
  have h₃ := (Nat.mul_le_mul_left (2 ^ s) h₁).trans h₂
  exact Nat.le_of_mul_le_mul_right (by simpa only [mul_left_comm, mul_comm, mul_assoc] using h₃ :
    (2 ^ s * B.ncard) * (2 ^ (6 * s) * 3 ^ (12 * s)) ≤
      N ^ (12 * s) * (2 ^ (6 * s) * 3 ^ (12 * s))) (by positivity)

private theorem votes_add_neg {α : Type} {k : ℕ} (f : α → Bool) (r : Fin k → α) :
    votes f r + votes (fun a => !f a) r = k := by
  simpa only [votes, Bool.not_eq_true', Bool.not_eq_true, Fintype.card_fin, Finset.card_univ] using
    (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => f (r i) = true))

private def splitCoins (k m : ℕ) : Coins (k * m) ≃ (Fin k → Coins m) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

private def rows (k m : ℕ) (r : Coins (k * m)) : List Bits :=
  List.ofFn fun i => List.ofFn (splitCoins k m r i)

private theorem flatten_rows (k m : ℕ) (r : Coins (k * m)) :
    (rows k m r).flatten = List.ofFn r := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  simp [splitCoins, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

private def amplified {m : ℕ} (f : Coins m → Bool) (s : ℕ) : Set (Coins ((12 * s) * m)) :=
  {r | 6 * s < votes f (splitCoins (12 * s) m r)}

private theorem amplified_small {m s : ℕ} (f : Coins m → Bool)
    (hf : 3 * {a | f a = true}.ncard ≤ 2 ^ m) :
    2 ^ s * (amplified f s).ncard ≤ 2 ^ ((12 * s) * m) := by
  let A : Set (Fin (12 * s) → Coins m) := {r | 6 * s ≤ votes f r}
  let e := splitCoins (12 * s) m
  have hA := tailBound f s (by simpa using hf)
  change 2 ^ s * A.ncard ≤ _ at hA
  have hsub : amplified f s ⊆ e ⁻¹' A := fun _ hr => Nat.le_of_lt hr
  refine (Nat.mul_le_mul_left _ (Set.ncard_le_ncard hsub)).trans ?_
  rw [Set.ncard_preimage_of_injective_subset_range e.injective (by simp [e.surjective.range_eq])]
  simpa [pow_mul, Nat.mul_comm] using hA

private theorem amplified_compl_small {m s : ℕ} (f : Coins m → Bool)
    (hf : 2 * 2 ^ m ≤ 3 * {a | f a = true}.ncard) :
    2 ^ s * (amplified f s)ᶜ.ncard ≤ 2 ^ ((12 * s) * m) := by
  let A : Set (Coins m) := {a | f a = true}
  have hsum : A.ncard + Aᶜ.ncard = 2 ^ m := by simpa using A.ncard_add_ncard_compl
  have hn : 3 * {a | !f a = true}.ncard ≤ Fintype.card (Coins m) := by
    have he : {a | !f a = true} = Aᶜ := by ext a; simp [A]
    rw [he]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    change 2 * 2 ^ m ≤ 3 * A.ncard at hf
    omega
  let B : Set (Fin (12 * s) → Coins m) := {r | 6 * s ≤ votes (fun a => !f a) r}
  let e := splitCoins (12 * s) m
  have he : (amplified f s)ᶜ = e ⁻¹' B := by
    ext r
    have hv := votes_add_neg f (e r)
    change (¬ 6 * s < votes f (e r)) ↔ 6 * s ≤ votes (fun a => !f a) (e r)
    omega
  rw [he, Set.ncard_preimage_of_injective_subset_range e.injective
    (by simp [e.surjective.range_eq])]
  simpa [B, pow_mul, Nat.mul_comm] using tailBound (fun a => !f a) s hn

private def shift {d : ℕ} (r : Coins d) : Equiv.Perm (Coins d) where
  toFun a i := xor (r i) (a i)
  invFun a i := xor (r i) (a i)
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp

private theorem shift_comm {d : ℕ} (r a : Coins d) : shift r a = shift a r := by
  funext i
  exact Bool.xor_comm _ _

private theorem shift_card {d : ℕ} (r : Coins d) (A : Set (Coins d)) :
    ((shift r) ⁻¹' A).ncard = A.ncard :=
  Set.ncard_preimage_of_injective_subset_range (shift r).injective
    (by rw [(shift r).surjective.range_eq]; exact Set.subset_univ _)

private theorem exists_cover {d : ℕ} (A : Set (Coins d)) (hA : 2 * Aᶜ.ncard ≤ 2 ^ d) :
    ∃ t : Fin (d + 1) → Coins d, ∀ r, ∃ i, shift r (t i) ∈ A := by
  classical
  let Bad (r : Coins d) : Set (Fin (d + 1) → Coins d) := {t | ∀ i, shift r (t i) ∉ A}
  have hBad (r : Coins d) : (Bad r).ncard = Aᶜ.ncard ^ (d + 1) := by
    let C := (shift r) ⁻¹' Aᶜ
    let e : (Bad r) ≃ (Fin (d + 1) → C) :=
      ⟨fun t i => ⟨t.1 i, t.2 i⟩, fun t => ⟨fun i => (t i).1, fun i => (t i).2⟩,
        fun _ => rfl, fun _ => rfl⟩
    let _ : Fintype (Bad r) := Fintype.ofFinite _
    let _ : Fintype C := Fintype.ofFinite _
    rw [← Set.fintypeCard_eq_ncard, Fintype.card_congr e, Fintype.card_fun,
      Fintype.card_fin, Set.fintypeCard_eq_ncard]
    exact congrArg (· ^ (d + 1)) (shift_card r Aᶜ)
  let U : Set (Fin (d + 1) → Coins d) := ⋃ r, Bad r
  have hU : U.ncard ≤ 2 ^ d * Aᶜ.ncard ^ (d + 1) := by
    refine (Set.ncard_iUnion_le_of_fintype _).trans ?_
    simp [hBad]
  have hpow := Nat.pow_le_pow_left hA (d + 1)
  rw [mul_pow] at hpow
  have hlt : 2 ^ d * Aᶜ.ncard ^ (d + 1) < (2 ^ d) ^ (d + 1) := by
    by_cases h : Aᶜ.ncard = 0
    · simp [h]
    · refine lt_of_lt_of_le ?_ hpow
      exact Nat.mul_lt_mul_of_pos_right (by rw [pow_succ]; omega) (by positivity)
  have hproper : U.ncard < (Set.univ : Set (Fin (d + 1) → Coins d)).ncard := by
    simpa using hU.trans_lt hlt
  obtain ⟨t, -, ht⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hproper
  refine ⟨t, fun r => ?_⟩
  by_contra! hr
  exact ht (Set.mem_iUnion.mpr ⟨r, hr⟩)

private theorem no_cover {d : ℕ} (A : Set (Coins d)) (ts : List (Coins d))
    (hA : ts.length * A.ncard < 2 ^ d) :
    ∃ r, ∀ t ∈ ts, shift r t ∉ A := by
  classical
  let U : Set (Coins d) := ⋃ i : Fin ts.length, (shift ts[i]) ⁻¹' A
  have hU : U.ncard ≤ ts.length * A.ncard := by
    refine (Set.ncard_iUnion_le_of_fintype _).trans ?_
    simp [shift_card]
  have hproper : U.ncard < (Set.univ : Set (Coins d)).ncard := by
    simpa using hU.trans_lt hA
  obtain ⟨r, -, hr⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hproper
  refine ⟨r, fun t ht h => hr ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ht
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  change shift (ts.get i) r ∈ A
  rw [hi, shift_comm]
  exact h

private theorem shifts_lt (m : ℕ) : (12 * (12 * (m + 1))) * m + 1 < 2 ^ (12 * (m + 1)) := by
  have hm : m + 1 ≤ 2 ^ m := by
    induction m with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  calc
    _ ≤ 256 * (m + 1) ^ 2 := by nlinarith
    _ ≤ 256 * (2 ^ m) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
    _ = 2 ^ (8 + m * 2) := by rw [pow_add, pow_mul]; rfl
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.ZipXor
open PHCollapse (polyDecode polyEncode polyFromRaw polyLengthLe polySize)
open Adleman (majorityVerifier isPolyTime_majorityVerifier)

private def frameList (ls : List Bits) : Bits := (ls.map delimit).flatten

private theorem frameList_append (ls rs : List Bits) :
    frameList (ls ++ rs) = frameList ls ++ frameList rs := by
  simp [frameList]

private theorem frameList_length (ls : List Bits) :
    (frameList ls).length = 2 * ls.flatten.length + ls.length := by
  induction ls with
  | nil => rfl
  | cons u ls ih =>
    change (delimit u ++ frameList ls).length =
      2 * (u ++ ls.flatten).length + (u :: ls).length
    simp only [List.length_append, length_delimit, List.length_cons, ih]
    omega

private theorem flat_length (ls : List Bits) (n : ℕ) (h : ∀ u ∈ ls, u.length = n) :
    ls.flatten.length = ls.length * n := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    rw [List.flatten_cons, List.length_append, h a (by simp),
      ih (fun u hu => h u (by simp [hu])), List.length_cons, Nat.add_mul]
    omega

private def flattenFrames : Bits → Bits := blocks [] (fun b => [b]) (fun _ => [])

private theorem flattenFrames_frameList (ls : List Bits) :
    flattenFrames (frameList ls) = ls.flatten := by
  induction ls with
  | nil => simp [flattenFrames, frameList]
  | cons a ls ih =>
    change flattenFrames (delimit a ++ frameList ls) = a ++ ls.flatten
    simpa [flattenFrames, blocks_frame, List.flatMap_singleton] using congrArg (a ++ ·) ih

private theorem frameCount (ls : List Bits) :
    (marks [false] (frameList ls)).length = ls.length := by
  rw [frameList, marks_frames]
  simp

private theorem frames_iff (s : Bits) :
    (undelimitBlocks s).isSome = true ↔ ∃ ls, s = frameList ls := by
  constructor
  · intro h
    obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp h
    exact ⟨ls, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hls⟩
  · rintro ⟨ls, rfl⟩
    simp [frameList, undelimitBlocks_flatten_delimit]

private abbrev first : Bits → Bits := field true false
private abbrev rest : Bits → Bits := field false true

private theorem read_fields (a b : Bits) :
    first (delimit a ++ b) = a ∧ rest (delimit a ++ b) = b := by
  simp [field_delimit]

private def second (a : Bits) : Bits := first (rest a)
private def afterSecond (a : Bits) : Bits := rest (rest a)
private def cut (l a r : Bits) : Bits := delimit l ++ delimit a ++ r

private theorem cut_fields (l a r : Bits) :
    first (cut l a r) = l ∧ second (cut l a r) = a ∧ afterSecond (cut l a r) = r := by
  simp [cut, List.append_assoc, second, afterSecond, (read_fields _ _).1, (read_fields _ _).2]

private def reassemble (a : Bits) : Bits := first a ++ delimit (second a) ++ afterSecond a

private def selects (s a : Bits) : Prop :=
  (undelimitBlocks (first a)).isSome = true ∧ reassemble a = s

private theorem selects_cut (ls : List Bits) (a : Bits) (rs : List Bits) :
    selects (frameList (ls ++ a :: rs)) (cut (frameList ls) a (frameList rs)) := by
  have h := cut_fields (frameList ls) a (frameList rs)
  exact ⟨by rw [h.1]; exact (frames_iff _).mpr ⟨ls, rfl⟩,
    by rw [reassemble, h.1, h.2.1, h.2.2, frameList_append]; simp [frameList, List.append_assoc]⟩

private theorem selected_mem_aux (ls pre : List Bits) (u suf : Bits)
    (h : frameList ls = frameList pre ++ (delimit u ++ suf)) : u ∈ ls := by
  induction pre generalizing ls with
  | nil =>
    cases ls with
    | nil =>
      have hlen := congrArg List.length h
      simp [frameList] at hlen
      omega
    | cons a ls =>
      change delimit a ++ frameList ls = delimit u ++ suf at h
      have he := congrArg undelimit h
      simp only [undelimit_delimit, Option.some.injEq, Prod.mk.injEq] at he
      simp [he.1]
  | cons b pre ih =>
    cases ls with
    | nil =>
      have hlen := congrArg List.length h
      simp [frameList] at hlen
      omega
    | cons a ls =>
      change delimit a ++ frameList ls =
        (delimit b ++ frameList pre) ++ (delimit u ++ suf) at h
      simp only [List.append_assoc] at h
      have he := congrArg undelimit h
      simp only [undelimit_delimit, Option.some.injEq, Prod.mk.injEq] at he
      exact List.mem_cons_of_mem _ (ih ls he.2)

private theorem selected_mem (ls : List Bits) (a : Bits) (h : selects (frameList ls) a) :
    second a ∈ ls := by
  obtain ⟨pre, hp⟩ := (frames_iff _).mp h.1
  exact selected_mem_aux ls pre _ _ (by simpa [reassemble, hp, List.append_assoc] using h.2.symm)

private theorem cut_length_le (ls : List Bits) (a : Bits) (rs : List Bits) :
    (cut (frameList ls) a (frameList rs)).length ≤ 2 * (frameList (ls ++ a :: rs)).length + 1 := by
  rw [frameList_append]
  change (delimit (frameList ls) ++ delimit a ++ frameList rs).length ≤
    2 * (frameList ls ++ (delimit a ++ frameList rs)).length + 1
  simp only [List.length_append, length_delimit]
  omega

private def readCoins (n : ℕ) (r : Bits) : Coins n := fun i => r[i.val]?.getD false

private theorem readCoins_ofFn {n : ℕ} (r : Coins n) : readCoins n (List.ofFn r) = r := by
  funext i
  simp [readCoins, i.isLt]

private theorem ofFn_readCoins {n : ℕ} (r : Bits) (hr : r.length = n) :
    List.ofFn (readCoins n r) = r := by
  apply List.ext_getElem
  · simp [hr]
  · intro i h₁ h₂
    simp [readCoins, h₂]

private theorem xor_ofFn {n : ℕ} (r a : Coins n) :
    List.zipWith xor (List.ofFn r) (List.ofFn a) = List.ofFn (shift r a) := by
  apply List.ext_getElem
  · simp [List.length_zipWith]
  · intro i hi hj
    rw [List.getElem_zipWith]
    simp [shift]

private theorem rows_eq {k m : ℕ} (ls : List Bits) (hl : ls.length = k)
    (hw : ∀ a ∈ ls, a.length = m) (r : Coins (k * m))
    (hr : ls.flatten = List.ofFn r) : ls = rows k m r := by
  let f (i : Fin k) : Coins m := readCoins m (ls[i.val]'(hl ▸ i.isLt))
  have hls : ls = List.ofFn (fun i => List.ofFn (f i)) := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp only [List.getElem_ofFn]
      exact (ofFn_readCoins _ (hw _ (List.getElem_mem _))).symm
  have he : rows k m ((splitCoins k m).symm f) = ls := by
    rw [hls]
    simp [rows]
  have hr' : (splitCoins k m).symm f = r := by
    apply List.ofFn_injective
    rw [← flatten_rows, he, hr]
  rw [← hr', he]

private def trial (R : Verifier) (z : Bits × Bits) : Bool :=
  R (first z.1, rest z.1, z.2)

private def majority (R : Verifier) (x w f : Bits) : Bool :=
  majorityVerifier (trial R) (delimit x ++ w, f)

private theorem majority_rows (R : Verifier) (x w : Bits) (m s : ℕ)
    (r : Coins ((12 * s) * m)) :
    majority R x w (frameList (rows (12 * s) m r)) = true ↔
      r ∈ amplified (fun a => R (x, w, List.ofFn a)) s := by
  let f : Coins m → Bool := fun a => R (x, w, List.ofFn a)
  let rr := splitCoins (12 * s) m r
  have hv := votes_add_neg f rr
  unfold majority majorityVerifier frameList
  rw [undelimitBlocks_flatten_delimit]
  simp only [Option.map_some, Option.getD_some, decide_eq_true_eq, rows, List.map_ofFn,
    trial, (read_fields _ _).1, (read_fields _ _).2]
  have he (b : Bool) :
      (List.ofFn fun i => f (rr i)).count b =
        (Finset.univ.filter fun i => f (rr i) = b).card := by
    simp
  change (List.ofFn (fun i => f (rr i))).count false <
    (List.ofFn (fun i => f (rr i))).count true ↔ 6 * s < votes f rr
  rw [he, he]
  have hn : (Finset.univ.filter fun i => f (rr i) = false).card = votes (fun a => !f a) rr := by
    simp [votes]
  change _ < votes f rr ↔ _
  rw [hn]
  omega

-- The operations of the matrix predicate are compositions of polynomial-time scans,
-- length comparisons, and the framed majority verifier.
private theorem polyPair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : Bits → α} {g : Bits → β} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x, g x)) := by
  apply polyDecode
  exact polyAppend ((hf.comp polyEncode).comp polyDelimit) (hg.comp polyEncode)

private theorem polyBin {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : Bits → α} {g : Bits → β} {op : α × β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) (h : IsPolyTime op) :
    IsPolyTime (fun x => op (f x, g x)) := (polyPair hf hg).comp h

private theorem polyTrial {R : Verifier} (hR : IsPolyTime R) : IsPolyTime (trial R) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hleft := (polyField true false).comp hu
  have hright := (polyField false true).comp hu
  apply polyFromRaw ((polyPair (hleft.comp (polyField true false))
    (polyPair (hleft.comp (polyField false true)) hright)).comp hR)
  rintro ⟨z, r⟩
  change R (first (unframeBits (first (delimit (bitEncode z) ++ bitEncode r))),
    rest (unframeBits (first (delimit (bitEncode z) ++ bitEncode r))),
    unframeBits (rest (delimit (bitEncode z) ++ bitEncode r))) = _
  simp [trial, (read_fields _ _).1, (read_fields _ _).2, unframeBits_encode]

private def lengthLe (a b : Bits) : Bool := decide (a.length ≤ b.length)

private theorem polyLe {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => lengthLe (a x) (b x)) :=
  polyBin hb ha polyLengthLe

private def lengthEq (a b : Bits) : Bool := lengthLe a b && lengthLe b a

private theorem lengthEq_true (a b : Bits) : lengthEq a b = true ↔ a.length = b.length := by
  simp only [lengthEq, lengthLe, Bool.and_eq_true, decide_eq_true_eq]
  exact le_antisymm_iff.symm

private theorem polyLengthEq {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => lengthEq (a x) (b x)) :=
  IsPolyTime.combine Bool.and (polyLe ha hb) (polyLe hb ha)

private theorem polyNoTrue : IsPolyTime (fun a : Bits => decide (true ∉ a)) := by
  let next (q b : Bool) : Bool × Bits := (q || b, [])
  let finish (q : Bool) : Bits := [!q]
  have h (q : Bool) (a : Bits) :
      scan next finish q a = [decide (q = false ∧ true ∉ a)] := by
    induction a generalizing q with
    | nil => cases q <;> rfl
    | cons b a ih => cases b <;> cases q <;> simp [scan, next, ih]
  apply polyEncoded ((polyBlocks [] (fun b => [b]) (fun _ => [])).comp (polyScan next finish false))
  intro a
  change scan next finish false (unframeBits (bitEncode a)) = [decide (true ∉ a)]
  simp [unframeBits_encode, h]

private def wordEq (a b : Bits) : Bool :=
  lengthEq a b && decide (true ∉ List.zipWith xor a b)

private theorem wordEq_true (a b : Bits) : wordEq a b = true ↔ a = b := by
  simp only [wordEq, Bool.and_eq_true, decide_eq_true_eq, lengthEq_true]
  induction a generalizing b with
  | nil => cases b <;> simp
  | cons x a ih =>
    cases b with
    | nil => simp
    | cons y b => cases x <;> cases y <;> simp [← ih b]

private theorem polyWordEq {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => wordEq (a x) (b x)) :=
  IsPolyTime.combine Bool.and (polyLengthEq ha hb)
    ((polyBin ha hb isPolyTime_zipWith_xor).comp polyNoTrue)

private def selectBit (v c : Bits) : Bool :=
  (undelimitBlocks (first c)).isSome && wordEq (reassemble c) v

private theorem selectBit_true (v c : Bits) : selectBit v c = true ↔ selects v c := by
  simp [selectBit, selects, wordEq_true]

private theorem polySelect {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun z => selectBit (a z) (b z)) := by
  have hpre := hb.comp (polyField true false)
  have hpost := hb.comp (polyField false true)
  have hr : IsPolyTime (fun z => reassemble (b z)) :=
    polyAppend (polyAppend hpre ((hpost.comp (polyField true false)).comp polyDelimit))
      (hpost.comp (polyField false true))
  exact IsPolyTime.combine Bool.and (hpre.comp polyUndelimitBlocksIsSome) (polyWordEq hr ha)

private noncomputable def repetitions (p : Polynomial ℕ) : Polynomial ℕ := 12 * (12 * (p + 1))
private noncomputable def dimension (p : Polynomial ℕ) : Polynomial ℕ := repetitions p * p
private noncomputable def coverLength (p : Polynomial ℕ) : Polynomial ℕ :=
  (dimension p + 1) * (2 * dimension p + 1)
private noncomputable def quantifierBound (p q : Polynomial ℕ) : Polynomial ℕ :=
  10 * (q + coverLength p + dimension p + repetitions p + 1)

private noncomputable def unary (p : Polynomial ℕ) (x : Bits) : Bits :=
  List.replicate (p.eval x.length) false

private noncomputable def checker (p q : Polynomial ℕ) (R : Verifier) (x c r a b : Bits) : Bool :=
  let w := first c
  let cover := rest c
  let f := first a
  let j := rest a
  let z := second j
  let valid := fun v => (undelimitBlocks v).isSome
  let count := marks [false]
  let common := lengthLe w (unary q x) && valid cover &&
    lengthLe (count cover) (unary (dimension p + 1) x)
  let reply := selectBit cover j && lengthEq z (unary (dimension p) x) &&
    valid f && lengthEq (count f) (unary (repetitions p) x) &&
    wordEq (flattenFrames f) (List.zipWith xor r z) && majority R x w f
  let row := !selectBit f b || lengthEq (second b) (unary p x)
  common && (!lengthEq r (unary (dimension p) x) || (reply && row))

private theorem checker_true (p q : Polynomial ℕ) (R : Verifier) (x c r a b : Bits) :
    checker p q R x c r a b = true ↔
      (first c).length ≤ q.eval x.length ∧
      (undelimitBlocks (rest c)).isSome = true ∧
      (marks [false] (rest c)).length ≤ (dimension p).eval x.length + 1 ∧
      (r.length = (dimension p).eval x.length →
        selects (rest c) (rest a) ∧ (second (rest a)).length = (dimension p).eval x.length ∧
        (undelimitBlocks (first a)).isSome = true ∧
        (marks [false] (first a)).length = (repetitions p).eval x.length ∧
        flattenFrames (first a) = List.zipWith xor r (second (rest a)) ∧
        majority R x (first c) (first a) = true ∧
        (selects (first a) b → (second b).length = p.eval x.length)) := by
  simp only [checker, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, lengthEq_true, lengthLe, decide_eq_true_eq, wordEq_true, selectBit_true,
    unary, List.length_replicate, Polynomial.eval_add, Polynomial.eval_one]
  tauto

private theorem polyChecker (p q : Polynomial ℕ) {R : Verifier} (hR : IsPolyTime R)
    {x c r a b : Bits → Bits} (hx : IsPolyTime x) (hc : IsPolyTime c) (hr : IsPolyTime r)
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => checker p q R (x s) (c s) (r s) (a s) (b s)) := by
  have hsize (p : Polynomial ℕ) : IsPolyTime (fun s => unary p (x s)) := hx.comp (polySize p)
  have hw := hc.comp (polyField true false)
  have hcover := hc.comp (polyField false true)
  have hf := ha.comp (polyField true false)
  have hj := ha.comp (polyField false true)
  have hz := (hj.comp (polyField false true)).comp (polyField true false)
  have hcount : IsPolyTime (marks [false]) := polyBlocks _ _ _
  have hcommon := IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (polyLe hw (hsize q))
      (hcover.comp polyUndelimitBlocksIsSome))
    (polyLe (hcover.comp hcount) (hsize (dimension p + 1)))
  have hmajority := polyBin (polyAppend (hx.comp polyDelimit) hw) hf
    (isPolyTime_majorityVerifier (polyTrial hR))
  have hreply := IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and
        (IsPolyTime.combine Bool.and (polySelect hcover hj)
          (polyLengthEq hz (hsize (dimension p))))
        (hf.comp polyUndelimitBlocksIsSome))
      (polyLengthEq (hf.comp hcount) (hsize (repetitions p))))
    (polyWordEq (hf.comp (polyBlocks [] (fun b => [b]) (fun _ => [])))
      (polyBin hr hz isPolyTime_zipWith_xor))
  have hrow := IsPolyTime.combine (fun u v => !u || v) (polySelect hf hb)
    (polyLengthEq ((hb.comp (polyField false true)).comp (polyField true false)) (hsize p))
  exact IsPolyTime.combine Bool.and hcommon
    (IsPolyTime.combine (fun u v => !u || v) (polyLengthEq hr (hsize (dimension p)))
      (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and hreply hmajority) hrow))

private def frameAt : ℕ → Bits → Bits
  | 0 => first
  | i + 1 => frameAt i ∘ rest

private theorem polyFrameAt (i : ℕ) : IsPolyTime (frameAt i) := by
  induction i with
  | zero => exact polyField _ _
  | succ i ih => exact (polyField _ _).comp ih

private noncomputable def kernel (p q : Polynomial ℕ) (R : Verifier)
    (v : Bits × List Bits) : Bool :=
  let s := bitEncode v
  let get (i : ℕ) := unframeBits (frameAt i s)
  checker p q R (get 0) (get 1) (get 2) (get 3) (get 4)

private theorem polyKernel (p q : Polynomial ℕ) {R : Verifier} (hR : IsPolyTime R) :
    IsPolyTime (kernel p q R) := by
  have hg (i : ℕ) : IsPolyTime (fun s => unframeBits (frameAt i s)) :=
    (polyFrameAt i).comp (polyBlocks _ _ _)
  exact polyEncode.comp (polyChecker p q hR (hg 0) (hg 1) (hg 2) (hg 3) (hg 4))

private theorem kernel_four (p q : Polynomial ℕ) (R : Verifier) (x c r a b : Bits) :
    kernel p q R (x, [c, r, a, b]) = checker p q R x c r a b := by
  have he : bitEncode (x, [c, r, a, b]) =
      delimit (bitEncode x) ++ (delimit (bitEncode c) ++ (delimit (bitEncode r) ++
        (delimit (bitEncode a) ++ (delimit (bitEncode b) ++ [])))) := by
    rfl
  simp only [kernel, he, frameAt, Function.comp_apply, (read_fields _ _).1, (read_fields _ _).2,
    unframeBits_encode]

private theorem eval_bound (p q : Polynomial ℕ) (n : ℕ) :
    (quantifierBound p q).eval n =
      10 * (q.eval n + ((dimension p).eval n + 1) * (2 * (dimension p).eval n + 1) +
        (dimension p).eval n + (repetitions p).eval n + 1) := by
  simp [quantifierBound, coverLength]

private theorem eval_repetitions (p : Polynomial ℕ) (n : ℕ) :
    (repetitions p).eval n = 12 * (12 * (p.eval n + 1)) := by
  simp [repetitions]

private theorem eval_dimension (p : Polynomial ℕ) (n : ℕ) :
    (dimension p).eval n = (repetitions p).eval n * p.eval n := by
  simp [dimension]

private theorem certificate_complete (p q : Polynomial ℕ) (R : Verifier) (x w : Bits)
    (hw : w.length ≤ q.eval x.length)
    (hy : 2 * 2 ^ (p.eval x.length) ≤
      3 * {u : Coins (p.eval x.length) | R (x, w, List.ofFn u) = true}.ncard) :
    AltQuant (quantifierBound p q).eval 4 true (kernel p q R) x := by
  let m := p.eval x.length
  let s := 12 * (m + 1)
  let d := (12 * s) * m
  let B := (quantifierBound p q).eval x.length
  let C := (d + 1) * (2 * d + 1)
  have hk : (repetitions p).eval x.length = 12 * s := eval_repetitions p _
  have hd : (dimension p).eval x.length = d := by rw [eval_dimension, hk]
  have hB : B = 10 * (q.eval x.length + C + d + 12 * s + 1) := by
    dsimp only [B]
    rw [eval_bound, hd, hk]
  let A := amplified (fun u : Coins m => R (x, w, List.ofFn u)) s
  have hsmall : 2 ^ s * Aᶜ.ncard ≤ 2 ^ d := amplified_compl_small _ hy
  have h2 : 2 ≤ 2 ^ s := by
    change 2 ^ 1 ≤ 2 ^ s
    exact Nat.pow_le_pow_right (by decide) (by dsimp [s]; omega)
  obtain ⟨t, ht⟩ := exists_cover A ((Nat.mul_le_mul_right _ h2).trans hsmall)
  let ts := List.ofFn fun i => List.ofFn (t i)
  have hts : ts.length = d + 1 := List.length_ofFn
  have hwidth : ∀ u ∈ ts, (u : Bits).length = d := by
    intro u hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
    exact List.length_ofFn
  have hcovLen : (frameList ts).length = C := by
    rw [frameList_length, flat_length ts d hwidth, hts]
    dsimp [C]
    ring
  have hc (a b r : Bits) (h :
      r.length = d →
        selects (frameList ts) (rest a) ∧ (second (rest a)).length = d ∧
        (undelimitBlocks (first a)).isSome = true ∧
        (marks [false] (first a)).length = 12 * s ∧
        flattenFrames (first a) = List.zipWith xor r (second (rest a)) ∧
        majority R x w (first a) = true ∧
        (selects (first a) b → (second b).length = m)) :
      checker p q R x (delimit w ++ frameList ts) r a b = true := by
    apply (checker_true p q R x _ r a b).mpr
    rw [(read_fields _ _).1, (read_fields _ _).2, hd, hk, frameCount, hts]
    exact ⟨hw, (frames_iff _).mpr ⟨ts, rfl⟩, le_rfl, h⟩
  simp only [AltQuant, kernel_four]
  refine ⟨delimit w ++ frameList ts, ?_, ?_⟩
  · change (delimit w ++ frameList ts).length ≤ B
    rw [List.length_append, length_delimit, hcovLen, hB]
    omega
  intro r _
  by_cases hr : r.length = d
  · let u := readCoins d r
    have hu : List.ofFn u = r := ofFn_readCoins r hr
    obtain ⟨i, hi⟩ := ht u
    let v := List.ofFn (t i)
    have hv : v ∈ ts := List.mem_ofFn.mpr ⟨i, rfl⟩
    obtain ⟨pre, post, htsplit⟩ := List.mem_iff_append.mp hv
    let j := cut (frameList pre) v (frameList post)
    have hj : (second j) = v := (cut_fields _ _ _).2.1
    have hsel : selects (frameList ts) j := by rw [htsplit]; exact selects_cut pre v post
    have hjlen : j.length ≤ 2 * C + 1 := by
      rw [← hcovLen, htsplit]
      exact cut_length_le pre v post
    let ys := rows (12 * s) m (shift u (t i))
    have hys : ys.length = 12 * s := List.length_ofFn
    have hrow : ∀ y ∈ ys, (y : Bits).length = m := by
      intro y hy
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hy
      exact List.length_ofFn
    have hflat : ys.flatten = List.ofFn (shift u (t i)) := flatten_rows _ _ _
    have hflen : (frameList ys).length = 2 * d + 12 * s := by
      rw [frameList_length, hflat, List.length_ofFn, hys]
    refine ⟨delimit (frameList ys) ++ j, ?_, fun b _ => hc _ _ _ fun _ => ?_⟩
    · change (delimit (frameList ys) ++ j).length ≤ B
      rw [List.length_append, length_delimit, hflen, hB]
      omega
    rw [(read_fields _ _).1, (read_fields _ _).2, hj, frameCount, hys, flattenFrames_frameList,
      hflat, ← hu, xor_ofFn]
    exact ⟨hsel, List.length_ofFn, (frames_iff _).mpr ⟨ys, rfl⟩, rfl, rfl,
      (majority_rows R x w m s _).mpr hi, fun hb => hrow _ (selected_mem ys b hb)⟩
  · exact ⟨[], Nat.zero_le _, fun b _ => hc _ b r fun h => (hr h).elim⟩

private theorem certificate_sound (p q : Polynomial ℕ) (R : Verifier) (x : Bits)
    (hn : ∀ w : Bits, w.length ≤ q.eval x.length →
      3 * {u : Coins (p.eval x.length) | R (x, w, List.ofFn u) = true}.ncard ≤
        2 ^ (p.eval x.length))
    (hc : AltQuant (quantifierBound p q).eval 4 true (kernel p q R) x) : False := by
  let m := p.eval x.length
  let s := 12 * (m + 1)
  let d := (12 * s) * m
  let B := (quantifierBound p q).eval x.length
  let C := (d + 1) * (2 * d + 1)
  have hk : (repetitions p).eval x.length = 12 * s := eval_repetitions p _
  have hd : (dimension p).eval x.length = d := by rw [eval_dimension, hk]
  have hB : B = 10 * (q.eval x.length + C + d + 12 * s + 1) := by
    dsimp only [B]
    rw [eval_bound, hd, hk]
  simp only [AltQuant, kernel_four, checker_true, hd, hk] at hc
  obtain ⟨c, -, hc⟩ := hc
  obtain ⟨a₀, -, ha₀⟩ := hc [] (Nat.zero_le _)
  obtain ⟨hw, hvalid, hcount, -⟩ := ha₀ [] (Nat.zero_le _)
  let w := first c
  obtain ⟨ts, hts⟩ := (frames_iff _).mp hvalid
  rw [hts, frameCount] at hcount
  let A := amplified (fun u : Coins m => R (x, w, List.ofFn u)) s
  have hsmall : 2 ^ s * A.ncard ≤ 2 ^ d := amplified_small _ (hn w hw)
  let shifts := ts.map (readCoins d)
  have hlt : shifts.length * A.ncard < 2 ^ d := by
    by_cases hempty : A.ncard = 0
    · simp [hempty]
    calc
      _ ≤ (d + 1) * A.ncard := Nat.mul_le_mul_right _ (by simpa [shifts] using hcount)
      _ < 2 ^ s * A.ncard := Nat.mul_lt_mul_of_pos_right (shifts_lt m) (Nat.pos_of_ne_zero hempty)
      _ ≤ _ := hsmall
  obtain ⟨r, hr⟩ := no_cover A shifts hlt
  have hrlen : (List.ofFn r).length ≤ B := by rw [List.length_ofFn, hB]; omega
  obtain ⟨a, -, ha⟩ := hc (List.ofFn r) hrlen
  obtain ⟨hsel, hzlen, hf, hnum, hflat, hyes, -⟩ := (ha [] (Nat.zero_le _)).2.2.2
    List.length_ofFn
  obtain ⟨ys, hys⟩ := (frames_iff _).mp hf
  rw [hys, frameCount] at hnum
  rw [hys, flattenFrames_frameList] at hflat
  have hrow : ∀ y ∈ ys, (y : Bits).length = m := by
    intro y hy
    obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hy
    let b := cut (frameList pre) y (frameList post)
    have hsel' : selects (first a) b := by rw [hys, hsplit]; exact selects_cut pre y post
    have hb : b.length ≤ B := by
      have := cut_length_le pre y post
      rw [← hsplit] at this
      have hsize : (frameList ys).length ≤ 2 * d + 12 * s := by
        rw [frameList_length, hnum, hflat, List.length_zipWith, List.length_ofFn, hzlen, min_self]
      change (cut (frameList pre) y (frameList post)).length ≤ B
      rw [hB]
      omega
    have h := (ha b hb).2.2.2 List.length_ofFn
    simpa only [b, (cut_fields (frameList pre) y (frameList post)).2.1] using
      h.2.2.2.2.2.2 hsel'
  let z := second (rest a)
  have hz : z ∈ ts := selected_mem ts _ (hts ▸ hsel)
  let t := readCoins d z
  have ht : t ∈ shifts := List.mem_map.mpr ⟨z, hz, rfl⟩
  have htz : List.ofFn t = z := ofFn_readCoins z hzlen
  change ys.flatten = List.zipWith xor (List.ofFn r) z at hflat
  rw [← htz, xor_ofFn] at hflat
  have hrows : ys = rows (12 * s) m (shift r t) := rows_eq ys hnum hrow _ hflat
  rw [hys, hrows] at hyes
  exact hr t ht ((majority_rows R x w m s _).mp hyes)

/-- **MA is contained in PH.** Every decision problem in the class $\mathsf{MA}$ is in the
polynomial hierarchy $\mathsf{PH}$.

Source: L. Babai, "Trading group theory for randomness",
Proceedings of the Seventeenth Annual ACM Symposium on Theory of Computing
(STOC 1985), 421-429 (MA ⊆ AM, AM ⊆ Π₂); L. J. Stockmeyer, "The polynomial-time
hierarchy", Theoretical Computer Science 3 (1977), 1-22 (PH); S. Arora and
B. Barak, Computational Complexity: A Modern Approach, 2009, Theorem 5.4
(PH ⊆ PSPACE) and Chapter 8. -/
public theorem ma_subset_ph :
    MA ⊆ PH
    := by
  rintro L ⟨p, q, R, hR, hL⟩
  apply Set.mem_iUnion.mpr
  refine ⟨4, quantifierBound p q, kernel p q R, polyKernel p q hR, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨w, hw, hy⟩ := (hL x).1 hx
    exact certificate_complete p q R x w hw hy
  · intro hc
    cases hx : L x with
    | false => exact (certificate_sound p q R x ((hL x).2 hx) hc).elim
    | true => rfl

end MetaMathlibExt.Complexity.KeyTheorems.MASubsetPH
