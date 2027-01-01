/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Lex
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.FixedPointFree
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.Group

/-!
# Coprime almost regular automorphisms of finite p-groups

For an automorphism of prime order `q` distinct from the group prime `p`, the number of
fixed points and `q` bound the index of a subgroup whose nilpotency class is bounded by a
function of `q` alone.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, Archive of Solved Problems,
Problem 8.81 (B.
Hartley). UnsolvedMath record UM-00700529 (`KOU-8.81`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

namespace PrimeWords

variable {A : Type} [LinearOrder A]

/- Strictly smaller than each proper nonempty suffix. -/
def Regular (w : List A) : Prop := w ≠ [] ∧
  ∀ u v : List A, u ≠ [] → v ≠ [] → w = u ++ v → w < v

def block (x : ℕ → A) (i l : ℕ) : List A := (List.range l).map (fun k => x (i + k))

omit [LinearOrder A] in
@[simp] lemma block_length (x : ℕ → A) (i l : ℕ) : (block x i l).length = l := by
  simp [block]

omit [LinearOrder A] in
lemma block_add (x : ℕ → A) (i a b : ℕ) :
    block x i (a + b) = block x i a ++ block x (i + a) b := by
  simp [block, List.range_add, Function.comp_def, add_assoc]

lemma append_cancel_lt (u v w : List A) : u ++ v < u ++ w ↔ v < w := by
  induction u with
  | nil => simp
  | cons x l ih =>
    change List.Lex (· < ·) (x :: (l ++ v)) (x :: (l ++ w)) ↔ _
    rw [List.lex_cons_iff]; exact ih

lemma append_lt {u v : List A} (h : u < v) (hp : ¬ u <+: v) (w : List A) : u ++ w < v := by
  change List.Lex (· < ·) u v at h
  change List.Lex (· < ·) (u ++ w) v
  induction h with
  | @nil x l => exact (hp ⟨x :: l, rfl⟩).elim
  | rel h => exact .rel h
  | cons _ ih =>
    refine .cons (ih ?_)
    rintro ⟨t, ht⟩
    exact hp ⟨t, by simp [ht]⟩

lemma le_append (u v : List A) : u ≤ u ++ v := by
  induction u with
  | nil => cases v with
    | nil => exact le_rfl
    | cons x t => exact le_of_lt (List.Lex.nil (r := (· < ·)))
  | cons x t ih =>
    rcases ih.eq_or_lt with h|h
    · exact le_of_eq (congrArg (x :: ·) h)
    · exact le_of_lt (List.Lex.cons h)

lemma block_lt_extend {x : ℕ → A} {i j h : ℕ} (hlt : block x i h < block x j h) (t : ℕ) :
    block x i (t + h) < block x j (t + h) := by
  rw [Nat.add_comm t, block_add, block_add]
  refine (append_lt hlt ?_ _).trans_le (le_append _ _)
  rintro ⟨r, hr⟩
  have he := congrArg List.length hr
  have hh : r = [] := by simpa using he
  rw [hh, List.append_nil] at hr
  exact hlt.ne hr

lemma return_regular (x : ℕ → A) (i d h : ℕ) (hd : 0 < d)
    (he : block x i h = block x (i + d) h)
    (hm : ∀ k, 0 < k → k < d → block x i h < block x (i + k) h) :
    Regular (block x i d) := by
  refine ⟨List.ne_nil_of_length_pos (by simpa using hd : 0 < (block x i d).length), ?_⟩
  intro u v hu hv hw
  have hd' := congrArg List.length hw
  simp only [block_length, List.length_append] at hd'
  have hu' := List.length_pos_of_ne_nil hu
  have hv' := List.length_pos_of_ne_nil hv
  have h1 := hm u.length hu' (by omega)
  have h2 := hm v.length hv' (by omega)
  have hvb : v = block x (i + u.length) v.length := by
    have hdrop := congrArg (List.drop u.length) hw
    rw [hd', block_add, List.drop_left' (block_length x i _), List.drop_left] at hdrop
    exact hdrop.symm
  have h3 := block_lt_extend h1 v.length
  rw [block_add, block_add, ← hvb, Nat.add_assoc, ← hd', ← he] at h3
  have hnp : ¬v <+: block x i d := by
    rintro ⟨t, ht⟩
    have eq : v = block x i v.length := by
      have hh := congrArg (List.take v.length) ht
      rw [List.take_left, hd', Nat.add_comm, block_add, List.take_left' (block_length x i _)] at hh
      exact hh
    rw [← eq, append_cancel_lt] at h3
    exact lt_asymm h2 h3
  by_contra! hbad
  have hlt := hbad.lt_of_ne (fun e => hnp (e ▸ List.prefix_rfl))
  have h4 := block_lt_extend h1 d
  rw [block_add, show d + h = v.length + (u.length + h) by omega, block_add, ← hvb] at h4
  exact (not_lt_of_ge (le_append _ _)) (h4.trans (append_lt hlt hnp _))

/- A finite alphabet forces two equal letters with only larger letters between. -/
lemma peak (s : Finset A) (x : ℕ → A) (l : ℕ)
    (hx : ∀ i < 2 ^ s.card, x (l + i) ∈ s) :
    ∃ i j, i < j ∧ j < 2 ^ s.card ∧ x (l + i) = x (l + j) ∧
      ∀ k, i < k → k < j → x (l + i) < x (l + k) := by
  induction s using Finset.strongInductionOn generalizing l with
  | _ s ih =>
    have hs : s.Nonempty := ⟨_, hx 0 (Nat.pow_pos (by decide))⟩
    let a := s.min' hs
    have ha : a ∈ s := s.min'_mem _
    let t := s.erase a
    let m := 2 ^ t.card
    have hc : 2 ^ s.card = m + m := by
      have he : t.card + 1 = s.card := Finset.card_erase_add_one ha
      rw [← he, pow_succ, mul_two]
    rw [hc] at hx ⊢
    have hm (r : ℕ) (hr : r ≤ m) :
        (∃ i < m, x (l + (r + i)) = a) ∨
        (∃ i j, i < j ∧ j < m + m ∧ x (l + i) = x (l + j) ∧
          ∀ k, i < k → k < j → x (l + i) < x (l + k)) := by
      by_cases he : ∃ i < m, x (l + (r + i)) = a
      · exact Or.inl he
      right
      push Not at he
      obtain ⟨i,j,hij,hj,hij',hk⟩ := ih t (Finset.erase_ssubset ha) (l + r) (by
        intro i hi
        rw [Nat.add_assoc]
        exact Finset.mem_erase.mpr ⟨he i hi, hx _ (by change i < m at hi; omega)⟩)
      change j < m at hj
      refine ⟨r + i, r + j, by omega, by omega, by simpa [add_assoc] using hij', ?_⟩
      intro k hi' hj'
      have hd := hk (k - r) (by omega) (by omega)
      rw [Nat.add_assoc, Nat.add_assoc l r, Nat.add_sub_of_le (by omega : r ≤ k)] at hd
      exact hd
    rcases hm 0 (Nat.zero_le _) with ⟨i,hi,he⟩ | h
    case inr => exact h
    rcases hm m le_rfl with ⟨j,hj,hf⟩ | h
    case inr => exact h
    rw [zero_add] at he
    have hnext : ∃ k, i < k ∧ x (l + k) = a := ⟨m + j, by omega, hf⟩
    obtain ⟨h1,h2⟩ := Nat.find_spec hnext
    have h3 := Nat.find_min' hnext (show i < m + j ∧ x (l + (m + j)) = a from ⟨by omega,hf⟩)
    refine ⟨i, Nat.find hnext, h1, by omega, he.trans h2.symm, fun k hik hkj => ?_⟩
    rw [he]
    exact lt_of_le_of_ne (s.min'_le _ (hx k (by omega)))
      (fun h => Nat.find_min hnext hkj ⟨hik,h.symm⟩)

variable {q : ℕ} [Fact q.Prime] (g : A → ZMod q)

def Good (x : ℕ → A) (s : ℕ → ZMod q) (L : ℕ) : Prop :=
  ∃ i d, i + d ≤ L ∧ s i = s (i + d) ∧ Regular (block x i d) ∧ g (x i) ≠ 0

omit [LinearOrder A] in
lemma window_eq {h i j : ℕ} {x : ℕ → A} (he : block x i h = block x j h) {k : ℕ}
    (hk : k < h) : x (i + k) = x (j + k) := by
  have hw := congrArg (fun w => w[k]?) he
  simpa [block, List.getElem?_range, hk] using hw

lemma windows_finite [Finite A] (h : ℕ) : ∃ t : Finset (List A),
    ∀ (x : ℕ → A) i, block x i h ∈ t := by
  classical
  let : Fintype A := Fintype.ofFinite _
  refine ⟨Finset.univ.image (List.ofFn : (Fin h → A) → _), fun x i => ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨fun k => x (i + k.val), Finset.mem_univ _, ?_⟩
  apply List.ext_getElem
  · simp
  · intro k hk hk'; simp [block]

lemma block_first_lt {h i j : ℕ} {x : ℕ → A} (h0 : 0 < h) (he : block x i h < block x j h) :
    x i ≤ x j := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  rw [Nat.succ_eq_add_one, Nat.add_comm t, block_add, block_add x j] at he
  have e (z : ℕ) : block x z 1 = [x z] := by simp [block]
  rw [e, e] at he
  by_contra! hh
  exact not_lt_of_gt he (List.Lex.rel hh)

omit [LinearOrder A] in
lemma same_start {S : Finset (ZMod q)} (hn : 0 ∉ S)
    {x : ℕ → A} {s : ℕ → ZMod q} {i j L h : ℕ} (hi : i + h ≤ L) (hj : j + h ≤ L)
    (hv : ∀ k < L, s (k + 1) = s k + g (x k)) (hs : ∀ k ≤ L, s k ∈ S)
    (he : block x i h = block x j h) (hw : ∀ a ∈ S, ∃ k ≤ h, s (i + k) = a) : s i = s j := by
  let d := s j - s i
  have hd (k : ℕ) (hk : k ≤ h) : s (i + k) + d = s (j + k) := by
    induction k with
    | zero => simp [d]
    | succ k ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc j, hv _ (by omega), hv (j + k) (by omega),
        add_right_comm, ih (by omega), window_eq he (by omega : k < h)]
  have step (a) (ha : a ∈ S) : a + d ∈ S := by
    obtain ⟨k,hk,rfl⟩ := hw a ha
    rw [hd _ hk]; exact hs _ (by omega)
  have hh (k : ℕ) : s i + (k : ZMod q) * d ∈ S := by
    induction k with
    | zero => simpa using hs i (by omega)
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]; exact step _ ih
  by_contra hc
  have hne : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
  apply hn
  simpa only [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hne, add_neg_cancel] using
    hh ((-s i / d).val)

lemma first_moves (hg : ∀ a b, g a = 0 → g b ≠ 0 → b < a)
    {x : ℕ → A} {i d h : ℕ} (hd : 0 < d) (hh : 0 < h)
    (he : block x i h = block x (i + d) h)
    (hm : ∀ k, 0 < k → k < d → block x i h < block x (i + k) h)
    (hw : ∃ k < h, g (x (i + k)) ≠ 0) : g (x i) ≠ 0 := by
  intro he0
  have hz (k : ℕ) (hk : k < h) : g (x (i + k)) = 0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hd' : k < d
      · by_cases hk0 : k = 0
        · simpa [hk0]
          using he0
        by_contra hne
        exact not_lt_of_ge (block_first_lt hh (hm k (by omega) hd')) (hg _ _ he0 hne)
      have e := window_eq he (by omega : k - d < h)
      rw [Nat.add_assoc, Nat.add_sub_of_le (by omega : d ≤ k)] at e
      rw [← e]; exact ih _ (by omega) (by omega)
  obtain ⟨k, hk, hm'⟩ := hw
  exact hm' (hz k hk)

lemma Good.shift {x : ℕ → A} {s : ℕ → ZMod q} {i l L : ℕ} (hi : i + l ≤ L)
    (hs : Good g (fun j => x (i + j)) (fun j => s (i + j)) l) : Good g x s L := by
  obtain ⟨j,d,hj,he,hr,hx⟩ := hs
  exact ⟨i + j, d, by omega, by simpa [Nat.add_assoc] using he,
    by simpa [block, Nat.add_assoc] using hr, hx⟩

lemma walk_aux [Finite A] (hg : ∀ a b, g a = 0 → g b ≠ 0 → b < a) (D m : ℕ) :
    ∃ L : ℕ, ∀ (S : Finset (ZMod q)), S.card ≤ m → 0 ∉ S →
      ∀ (x : ℕ → A) (s : ℕ → ZMod q),
      (∀ i < L, s (i + 1) = s i + g (x i)) → (∀ i ≤ L, s i ∈ S) →
      (∀ i, i + D ≤ L → ∃ k < D, g (x (i + k)) ≠ 0) → Good g x s L := by
  classical
  induction m with
  | zero =>
    refine ⟨0, fun S hS _ _ s _ hs _ => ?_⟩
    have hz := hs 0 le_rfl
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)] at hz
    exact (Finset.notMem_empty _ hz).elim
  | succ m ih =>
    obtain ⟨l, hl⟩ := ih
    let h := l + D + 1
    obtain ⟨t,ht⟩ := windows_finite (A := A) h
    let N := 2 ^ t.card
    refine ⟨N + h, ?_⟩
    intro S hS h0 x s hv hs hmove
    by_contra hb
    have hw (i : ℕ) (hi : i < N) (a) (ha : a ∈ S) : ∃ k ≤ h, s (i + k) = a := by
      by_contra! ha'
      apply hb
      apply Good.shift g (i := i) (l := l) (by unfold h; omega)
      refine hl (S.erase a) (by have := Finset.card_erase_lt_of_mem ha; omega)
        (fun hmem => h0 (Finset.mem_of_mem_erase hmem)) _ _ ?_ ?_ ?_
      · intro j hj
        rw [← Nat.add_assoc]
        exact hv _ (by unfold h; omega)
      · intro j hj
        exact Finset.mem_erase.mpr ⟨ha' _ (by unfold h; omega),hs _ (by unfold h; omega)⟩
      · intro j hj
        obtain ⟨k,hk,hk'⟩ := hmove (i+j) (by unfold h; omega)
        exact ⟨k,hk,by rwa [← Nat.add_assoc]⟩
    obtain ⟨i,j,hij,hj,he,hm⟩ := peak t (fun i => block x i h) 0 (fun _ _ => ht _ _)
    simp only [zero_add] at he hm
    change j < N at hj
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij.le
    have hd : 0 < d := by omega
    have hm' (k : ℕ) (h1 : 0 < k) (h2 : k < d) := hm (i + k) (by omega) (by omega)
    apply hb
    refine ⟨i,d,by omega, same_start g h0 (by omega) (by omega) hv hs he (hw i (by omega)),
      return_regular x i d h hd he hm', first_moves g hg hd (Nat.succ_pos _) he hm' ?_⟩
    obtain ⟨k, hk, hk'⟩ := hmove i (by unfold h; omega)
    exact ⟨k, by omega, hk'⟩

/- A walk avoiding one vertex on a prime cycle must either stand still for D steps
or contain a closed, nonconstant segment strictly smaller than each proper suffix. -/
theorem walk_bound [Finite A] (hg : ∀ a b, g a = 0 → g b ≠ 0 → b < a) (D : ℕ) :
    ∃ L : ℕ, ∀ (x : ℕ → A) (s : ℕ → ZMod q),
      (∀ i < L, s (i + 1) = s i + g (x i)) → (∀ i ≤ L, s i ≠ 0) →
      (∀ i, i + D ≤ L → ∃ k < D, g (x (i + k)) ≠ 0) → Good g x s L := by
  classical
  let S := (Finset.univ : Finset (ZMod q)).erase 0
  obtain ⟨L, hL⟩ := walk_aux g hg D S.card
  refine ⟨L, fun x s hv hs => hL S le_rfl (Finset.notMem_erase _ _) x s hv ?_⟩
  exact fun i hi => Finset.mem_erase.mpr ⟨hs i hi, Finset.mem_univ _⟩

end PrimeWords

namespace PrimeWords

variable {A B : Type} [LinearOrder A]

lemma regular_split {w : List A} (hr : Regular w) (hlen : 2 ≤ w.length) :
    ∃ u v : List A, w = u ++ v ∧ Regular u ∧ Regular v ∧ u ++ v < v ++ u := by
  classical
  let F := w.tails.toFinset.filter (fun s => s ≠ [] ∧ s ≠ w)
  have hF (s : List A) : s ∈ F ↔ s ≠ [] ∧ ∃ t ≠ [], t ++ s = w := by
    simp only [F, Finset.mem_filter, List.mem_toFinset, List.mem_tails]
    constructor
    · rintro ⟨⟨t,ht⟩,hs,hne⟩
      exact ⟨hs,t,fun he => hne (by simpa [he] using ht),ht⟩
    · rintro ⟨hs,t,ht,rfl⟩
      refine ⟨⟨t,rfl⟩,hs,fun he => ?_⟩
      have := congrArg List.length he
      simp [ht] at this
  have hn : F.Nonempty := by
    refine ⟨w.drop 1, (hF _).mpr ⟨List.ne_nil_of_length_pos ?_,w.take 1,
      List.ne_nil_of_length_pos ?_, List.take_append_drop _ _⟩⟩ <;> simp <;> omega
  let v := F.min' hn
  obtain ⟨hv,u,hu,he⟩ := (hF v).mp (F.min'_mem _)
  have hle (s) (hs : s ≠ []) (t) (ht : t ≠ []) (he : t ++ s = w) : v ≤ s :=
    F.min'_le _ ((hF _).mpr ⟨hs,t,ht,he⟩)
  refine ⟨u,v,he.symm,⟨hu,?_⟩,⟨hv,?_⟩,?_⟩
  · rintro p s hp hs rfl
    have hw := hr.2 p (s ++ v) hp (by simp [hs]) (by rw [← he, List.append_assoc])
    rw [← he] at hw
    by_contra! hbad
    by_cases hpre : s <+: p ++ s
    · obtain ⟨t,ht⟩ := hpre
      have ht' : t ≠ [] := by
        intro h
        have := congrArg List.length ht
        simp [h, hp] at this
      have hh := hle (t ++ v) (by simp [hv]) s hs (by rw [← List.append_assoc,ht,he])
      rw [← ht,List.append_assoc,append_cancel_lt] at hw
      exact not_lt_of_ge hh hw
    · have hlt : s < p ++ s := hbad.lt_of_ne (fun e => hpre (e ▸ List.prefix_rfl))
      exact lt_asymm hw ((append_lt hlt hpre v).trans_le (le_append _ _))
  · intro p s hp hs hps
    have hh := hle s hs (u ++ p) (by simp [hu]) (by rw [List.append_assoc,← hps,he])
    exact hh.lt_of_ne (by
      intro h
      rw [h] at hps
      have := congrArg List.length hps
      simp [hp] at this)
  · rw [he]; exact (hr.2 _ _ hu hv he.symm).trans_le (le_append _ _)

lemma append_lt_eqLen {u v : List A} (hlt : u < v) (he : u.length = v.length) (s t : List A) :
    u ++ s < v ++ t := by
  refine (append_lt hlt ?_ _).trans_le (le_append _ _)
  rintro ⟨r,rfl⟩
  have hr : r = [] := by simpa using he
  exact hlt.ne (by simp [hr])

lemma lex_pairs {u u' v v' : List A} (hu : u ≤ u') (h : u.length = u'.length) (hv : v ≤ v') :
    u ++ v ≤ u' ++ v' := by
  rcases hu.eq_or_lt with rfl|hlt
  · rcases hv.eq_or_lt with rfl|hlt
    · exact le_rfl
    exact le_of_lt ((append_cancel_lt _ _ _).mpr hlt)
  · exact (append_lt_eqLen hlt h _ _).le

/- Commutator expansion in a fixed context, retaining only nonvanishing information. -/
structure Rules (P : List B → Prop) (br : B → B → B) : Prop where
  swap : ∀ l r a b, P (l ++ [a, b] ++ r) → P (l ++ [b, a] ++ r) ∨ P (l ++ [br a b] ++ r)
  expand : ∀ l r a b, P (l ++ [br a b] ++ r) → P (l ++ [a, b] ++ r) ∨ P (l ++ [b, a] ++ r)

variable (lab : B → A) (br : B → B → B)

inductive Compression : List B → B → Prop
  | leaf (b : B) : Compression [b] b
  | link {u v : List B} {a b : B} (hu : Compression u a) (hv : Compression v b)
      (h : (u ++ v).map lab < (v ++ u).map lab) : Compression (u ++ v) (br a b)

lemma compress_regular (w : List B) (hr : Regular (w.map lab)) :
    ∃ z, Compression lab br w z := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hn' : 2 ≤ (w.map lab).length
    · obtain ⟨u,v,hw,hu,hv,hlt⟩ := regular_split hr hn'
      obtain ⟨s,t,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp hw
      have hs : 0 < s.length := by simpa using List.length_pos_of_ne_nil hu.1
      have ht : 0 < t.length := by simpa using List.length_pos_of_ne_nil hv.1
      rw [List.length_append] at hn
      obtain ⟨z,hz⟩ := ih _ (by omega : s.length < n) s hu rfl
      obtain ⟨y,hy⟩ := ih _ (by omega : t.length < n) t hv rfl
      exact ⟨_, Compression.link hz hy (by simpa only [List.map_append] using hlt)⟩
    · have hp := List.length_pos_of_ne_nil hr.1
      rw [List.length_map] at hn' hp
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (by omega : w.length = 1)
      exact ⟨b, .leaf b⟩

variable {lab br} {P : List B → Prop}

def Alt (lab : B → A) (P : List B → Prop) (R : List A → List A → Prop) (l w r : List B) : Prop :=
  ∃ t : List B, w.length = t.length ∧ R (w.map lab) (t.map lab) ∧ P (l ++ t ++ r)

def CanExpand (lab : B → A) (P : List B → Prop) (w : List B) (z : B) :=
  ∀ l r : List B, P (l ++ [z] ++ r) → Alt lab P (· ≤ ·) l w r

lemma expand_pair {u v : List B} {a b : B} (hu : CanExpand lab P u a)
    (hv : CanExpand lab P v b) (l r) (h : P (l ++ [a, b] ++ r)) :
    Alt lab P (· ≤ ·) l (u ++ v) r := by
  obtain ⟨s,hs,hsm,hs'⟩ := hu l (b :: r) (by simpa using h)
  obtain ⟨t,ht,htm,ht'⟩ := hv (l ++ s) r (by simpa using hs')
  refine ⟨s ++ t,by simp [hs,ht],?_,by simpa [List.append_assoc] using ht'⟩
  rw [List.map_append,List.map_append]
  exact lex_pairs hsm (by simpa using hs) htm

lemma Alt.rotate {w v l r : List B} (h : Alt lab P (· ≤ ·) l (v ++ w) r)
    (hlt : (w ++ v).map lab < (v ++ w).map lab) : Alt lab P (· < ·) l (w ++ v) r := by
  obtain ⟨t, ht, he, hp⟩ := h
  exact ⟨t, by rw [← ht,List.length_append,List.length_append,add_comm], hlt.trans_le he, hp⟩

lemma Compression.expand {w : List B} {z : B} (hc : Compression lab br w z)
    (hr : Rules P br) : CanExpand lab P w z := by
  induction hc with
  | leaf b => exact fun _ _ h => ⟨_,rfl,le_rfl,h⟩
  | @link u v a b hu hv hlt iu iv =>
    intro l r h
    rcases hr.expand l r a b h with hp|hp
    · exact expand_pair iu iv l r hp
    obtain ⟨t,ht,hmt,ht'⟩ := (expand_pair iv iu l r hp).rotate hlt
    exact ⟨t,ht,hmt.le,ht'⟩

lemma Compression.swap {w : List B} {z : B} (hc : Compression lab br w z)
    (hr : Rules P br) (l r : List B) (h : P (l ++ w ++ r)) :
    P (l ++ [z] ++ r) ∨ Alt lab P (· < ·) l w r := by
  induction hc generalizing l r with
  | leaf b => exact Or.inl h
  | @link u v a b hu hv hlt iu iv =>
    rcases iu l (v ++ r) (by simpa [List.append_assoc] using h) with hp|⟨s,hs,hsm,hs'⟩
    · rcases iv (l ++ [a]) r (by simpa [List.append_assoc] using hp) with hp'|⟨t,ht,htm,ht'⟩
      · rcases hr.swap l r a b (by simpa [List.append_assoc] using hp') with he|he
        · exact Or.inr ((expand_pair (hv.expand hr) (hu.expand hr) l r he).rotate hlt)
        · exact Or.inl he
      · obtain ⟨s,hs,hsm,hs'⟩ := hu.expand hr l (t ++ r) (by simpa [List.append_assoc] using ht')
        refine Or.inr ⟨s ++ t,by simp [hs,ht],?_,by simpa [List.append_assoc] using hs'⟩
        rw [List.map_append,List.map_append]
        exact ((append_cancel_lt _ _ _).mpr htm).trans_le (lex_pairs hsm (by simpa using hs) le_rfl)
    · refine Or.inr ⟨s ++ v,by simp [hs],?_,by simpa [List.append_assoc] using hs'⟩
      rw [List.map_append,List.map_append]
      exact append_lt_eqLen hsm (by simpa using hs) _ _

variable {q : ℕ} [Fact q.Prime] (g : A → ZMod q)

lemma Compression.sum {w : List B} {z : B} (hc : Compression lab br w z)
    (hb : ∀ a b, g (lab (br a b)) = g (lab a) + g (lab b)) :
    g (lab z) = ((w.map lab).map g).sum := by
  induction hc with
  | leaf b => simp
  | link hu hv _ iu iv => rw [hb,iu,iv,List.map_append,List.map_append,List.sum_append]

omit [LinearOrder A] in
lemma block_sum {s : ℕ → ZMod q} {x : ℕ → A} {L : ℕ}
    (hv : ∀ i < L, s (i + 1) = s i + g (x i)) (i d : ℕ) (hle : i + d ≤ L) :
    s (i + d) = s i + ((block x i d).map g).sum := by
  induction d with
  | zero => simp [block]
  | succ d ih =>
    rw [← Nat.add_assoc, hv _ (by omega), ih (by omega), block_add,
      List.map_append, List.sum_append, add_assoc]
    simp [block]

def Walks (lab : B → A) (P : List B → Prop) (D : ℕ) :=
  ∀ w, P w → ∃ (x : ℕ → A) (s : ℕ → ZMod q), w.map lab = block x 0 w.length ∧
    (∀ i < w.length, s (i + 1) = s i + g (x i)) ∧ (∀ i ≤ w.length, s i ≠ 0) ∧
    (∀ i, i + D ≤ w.length → ∃ k < D, g (x (i + k)) ≠ 0)

lemma good_factor {w : List B} {x : ℕ → A} {s : ℕ → ZMod q} {L : ℕ}
    (he : w.map lab = block x 0 w.length)
    (hv : ∀ i < w.length, s (i + 1) = s i + g (x i)) (hl : L ≤ w.length)
    (h : Good g x s L) :
    ∃ (l : List B) (a : B) (t r : List B), w = l ++ (a :: t) ++ r ∧ l.length + (a :: t).length ≤ L ∧
      Regular ((a :: t).map lab) ∧ g (lab a) ≠ 0 ∧ (((a :: t).map lab).map g).sum = 0 := by
  obtain ⟨i,d,hid,hs,hr,hn⟩ := h
  have hw : w.map lab = (block x 0 i ++ block x i d) ++ block x (i + d) (w.length - (i + d)) := by
    have hh := block_add x 0 (i + d) (w.length - (i + d))
    rw [Nat.add_sub_of_le (hid.trans hl), block_add x 0 i, zero_add, zero_add] at hh
    exact he.trans hh
  obtain ⟨p,r,hw',hp,_⟩ := List.map_eq_append_iff.mp hw
  obtain ⟨l,u,hp',hl',hu⟩ := List.map_eq_append_iff.mp hp
  have hll : l.length = i := by simpa using congrArg List.length hl'
  have hul : u.length = d := by simpa using congrArg List.length hu
  have hsum := block_sum g hv i d (hid.trans hl)
  rw [← hs, eq_comm, add_eq_left] at hsum
  cases u with
  | nil => exact (hr.1 hu.symm).elim
  | cons a t =>
    refine ⟨l,a,t, r,by rw [hw',hp'], by rw [hll,hul]; exact hid,hu.symm ▸ hr,?_,by rw [hu,hsum]⟩
    have hd : 0 < d := by rw [← hul]; simp
    have he0 := congrArg (fun w => w[0]?) hu
    have hh : lab a = x i := by simpa [block,List.getElem?_range,hd] using he0
    rwa [hh]

lemma improve {w : List B} {L : ℕ} (hg : ∀ a b, g a = 0 → g b ≠ 0 → b < a)
    (hb : ∀ a b, g (lab (br a b)) = g (lab a) + g (lab b)) (hr : Rules P br) (hp : P w)
    (hw : ∃ (l : List B) (a : B) (t r : List B), w = l ++ (a :: t) ++ r ∧
      l.length + (a :: t).length ≤ L ∧
      Regular ((a :: t).map lab) ∧ g (lab a) ≠ 0 ∧ (((a :: t).map lab).map g).sum = 0) :
    ∃ v : List B, P v ∧ w.length ≤ v.length + L ∧ (w.map lab).take L < (v.map lab).take L := by
  obtain ⟨l,a,t,r,rfl,hlen,hw,ha,hs⟩ := hw
  obtain ⟨z,hz⟩ := compress_regular lab br _ hw
  rcases hz.swap hr l r hp with h|⟨t',ht,hm,h⟩
  · have hl := hg _ _ ((hz.sum g hb).trans hs) ha
    refine ⟨l ++ [z] ++ r,h,by simp; simp only [List.length_cons] at hlen; omega,?_⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hlen
    rw [hk, Nat.add_assoc]
    simp only [List.map_append,List.append_assoc,List.map_cons,List.cons_append,
      List.nil_append,List.length_cons]
    rw [List.take_append, List.take_append (l₁ := l.map lab) (l₂ := lab z :: r.map lab),
      append_cancel_lt]
    rw [List.length_map, show l.length + (t.length + 1 + k) - l.length = t.length + k + 1 by omega,
      List.take_succ_cons, List.take_succ_cons]
    exact List.Lex.rel hl
  · refine ⟨l ++ t' ++ r,h, by simp only [List.length_append,ht]; omega,?_⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hlen
    rw [hk]
    simp only [List.map_append]
    have h1 : (l.map lab ++ (a :: t).map lab).length = l.length + (a :: t).length := by simp
    have h2 : (l.map lab ++ t'.map lab).length = l.length + (a :: t).length := by simp [ht]
    rw [List.take_append, List.take_append (l₁ := l.map lab ++ t'.map lab),
      List.take_of_length_le (h1.trans_le (Nat.le_add_right _ k)),
      List.take_of_length_le (h2.trans_le (Nat.le_add_right _ k))]
    exact append_lt_eqLen ((append_cancel_lt _ _ _).mpr hm) (h1.trans h2.symm) _ _

/- Uniform product length bound. The alphabet and D alone enter the bound;
the operators, bracket, and predicate may vary. -/
theorem action_bound [Finite A] (hg : ∀ a b, g a = 0 → g b ≠ 0 → b < a) (D : ℕ) :
    ∃ N : ℕ, ∀ (B : Type) (lab : B → A) (br : B → B → B) (P : List B → Prop),
      (∀ a b, g (lab (br a b)) = g (lab a) + g (lab b)) → Rules P br →
      Walks g lab P D → ∀ w, P w → w.length ≤ N := by
  classical
  obtain ⟨L,hL⟩ := walk_bound g hg D
  obtain ⟨T, hT⟩ := windows_finite (A := A) L
  refine ⟨(T.card + 2) * L, ?_⟩
  intro B lab br P hb hr hw
  let score (w : List B) := (w.map lab).take L
  let bigger (w : List B) := T.filter (score w < ·)
  have hm (w : List B) (hp : P w) (hl : L ≤ w.length) : score w ∈ T := by
    obtain ⟨x, _, he, _⟩ := hw w hp
    unfold score
    rw [he, ← Nat.add_sub_of_le hl, block_add, List.take_left' (block_length x 0 _)]
    exact hT _ _
  have step (w : List B) (hp : P w) (hl : L ≤ w.length) :
      ∃ v : List B, P v ∧ w.length ≤ v.length + L ∧ score w < score v := by
    obtain ⟨x,s,he,hv,hs,hz⟩ := hw w hp
    exact improve g hg hb hr hp (good_factor g he hv hl (hL x s
      (fun i hi => hv i (hi.trans_le hl)) (fun i hi => hs i (hi.trans hl))
      (fun i hi => hz i (hi.trans hl))))
  have main (k : ℕ) (w : List B) (hp : P w) (hk : (bigger w).card ≤ k) : w.length ≤ (k+2)*L := by
    induction k using Nat.strong_induction_on generalizing w with
    | ind k ih =>
      by_cases h : w.length ≤ L + L
      · rw [Nat.add_mul, two_mul]; omega
      obtain ⟨v,hv,hl,hlt⟩ := step w hp (by omega)
      have hsub : bigger v ⊂ bigger w := by
        apply (Finset.ssubset_iff_of_subset (show bigger v ⊆ bigger w from fun a ha => by
          obtain ⟨ha',he⟩ := Finset.mem_filter.mp ha
          exact Finset.mem_filter.mpr ⟨ha',hlt.trans he⟩)).mpr
        exact ⟨score v, Finset.mem_filter.mpr ⟨hm v hv (by omega),hlt⟩,
          fun he => (lt_irrefl (score v)) (Finset.mem_filter.mp he).2⟩
      have hlt' := (Finset.card_lt_card hsub).trans_le hk
      have bound := ih _ hlt' v hv le_rfl
      apply le_trans hl
      calc
        v.length + L ≤ ((bigger v).card + 2) * L + L := Nat.add_le_add_right bound _
        _ = ((bigger v).card + 2 + 1) * L := (Nat.succ_mul _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  exact fun w hp => main _ w hp (Finset.card_filter_le _ _)

end PrimeWords

namespace PrimeWords

variable {q : ℕ} [Fact q.Prime] {B : Type} {δ : B → ZMod q} {br : B → B → B}
  {P : List B → Prop} {fresh : ℕ → B → Prop}

/- Different levels give commuting opposite-degree operators;
degree-zero factors have fresh representatives. -/
structure Quiet (δ : B → ZMod q) (br : B → B → B) (P : List B → Prop)
    (fresh : ℕ → B → Prop) : Prop extends Rules P br where
  deg : ∀ x y, δ (br x y) = δ x + δ y
  stay : ∀ i x z, fresh i x → δ z = 0 → fresh i (br x z)
  cross : ∀ i j x y, i < j → fresh i x → fresh j y → δ x + δ y = 0 →
    ∀ l r, ¬P (l ++ [br x y] ++ r)
  freeze : ∀ i : ℕ, i < q * (2 * q) → ∀ l r z, δ z = 0 → P (l ++ [z] ++ r) →
    ∃ x y, fresh i x ∧ fresh i y ∧ δ x ≠ 0 ∧ δ y = -δ x ∧ P (l ++ [br x y] ++ r)
  short : ∀ a : ZMod q, a ≠ 0 → ∀ l w r, (∀ x ∈ w, δ x = a) → P (l ++ w ++ r) → w.length < q

lemma push_neutral (H : Quiet δ br P fresh) (U : B → Prop)
    (hU : ∀ x z, U x → δ z = 0 → U (br x z)) (l w r : List B) (z : B)
    (hz : δ z = 0) (hw : ∀ x ∈ w, U x) (hp : P (l ++ w ++ [z] ++ r)) :
    ∃ w' : List B, w'.length = w.length ∧ (∀ x ∈ w', U x) ∧
      (P (l ++ w' ++ r) ∨ P (l ++ [z] ++ w' ++ r)) := by
  induction w using List.reverseRecOn generalizing r with
  | nil => exact ⟨[], rfl, hw, Or.inr (by simpa using hp)⟩
  | append_singleton w x ih =>
    have hu : U x := hw _ (by simp)
    have hv : ∀ y ∈ w, U y := fun y hy => hw y (by simp [hy])
    rcases H.swap (l ++ w) r x z (by simpa [List.append_assoc] using hp) with h|h
    · obtain ⟨v,hv',hvU,ht⟩ := ih (x :: r) hv (by simpa [List.append_assoc] using h)
      refine ⟨v ++ [x], by simp [hv'], ?_, by simpa [List.append_assoc] using ht⟩
      simpa only [List.forall_mem_append, List.forall_mem_singleton] using And.intro hvU hu
    · refine ⟨w ++ [br x z], by simp, ?_, Or.inl (by simpa [List.append_assoc] using h)⟩
      simpa only [List.forall_mem_append, List.forall_mem_singleton] using
        And.intro hv (hU _ _ hu hz)

def Earlier (δ : B → ZMod q) (fresh : ℕ → B → Prop) (i : ℕ) (a : ZMod q) (x : B) :=
  δ x = a ∧ ∃ j < i, fresh j x

lemma earlier_stay (H : Quiet δ br P fresh) (i : ℕ) (a : ZMod q) (x z : B)
    (hx : Earlier δ fresh i a x) (hz : δ z = 0) : Earlier δ fresh i a (br x z) := by
  obtain ⟨hd,j,hj,hf⟩ := hx
  exact ⟨by rw [H.deg,hd,hz,add_zero], j,hj,H.stay _ _ _ hf hz⟩

lemma push_fresh (H : Quiet δ br P fresh) (i : ℕ) (a : ZMod q) (l w r : List B) (z : B)
    (hz : δ z = a) (hf : fresh i z) (hw : ∀ x ∈ w, Earlier δ fresh i (-a) x)
    (hp : P (l ++ w ++ [z] ++ r)) : P (l ++ [z] ++ w ++ r) := by
  induction w using List.reverseRecOn generalizing r with
  | nil => simpa using hp
  | append_singleton w x ih =>
    obtain ⟨hd,j,hj,hx⟩ := hw x (by simp)
    have h := (H.swap (l ++ w) r x z (by simpa [List.append_assoc] using hp)).resolve_right
      (H.cross j i x z hj hx hf (by rw [hd,hz,neg_add_cancel]) _ _)
    simpa [List.append_assoc] using ih (x :: r) (fun y hy => hw y (by simp [hy]))
      (by simpa [List.append_assoc] using h)

inductive Tiles (δ : B → ZMod q) (br : B → B → B) (fresh : ℕ → B → Prop) (a : ZMod q) :
    ℕ → List B → ℕ → Prop
  | nil (i) : Tiles δ br fresh a i [] 0
  | zero {i n z w} (hz : δ z = 0) (h : Tiles δ br fresh a (i + 1) w n) :
      Tiles δ br fresh a i (z :: w) n
  | pos {i n x y w} (hx : fresh i x) (hy : fresh i y) (hd : δ x = a) (he : δ y = -a)
      (h : Tiles δ br fresh a (i + 1) w n) : Tiles δ br fresh a i (x :: y :: w) (n + 1)
  | neg {i n x y w} (h1 : Tiles δ br fresh a i (y :: x :: w) (n + 1))
      (h2 : Tiles δ br fresh a i (br x y :: w) n) : Tiles δ br fresh a i (x :: y :: w) n

omit [Fact q.Prime] in
lemma earlier_mono {i : ℕ} {a : ZMod q} {x : B} (hx : Earlier δ fresh i a x) :
    Earlier δ fresh (i + 1) a x := by
  obtain ⟨hd,j,hj,hf⟩ := hx
  exact ⟨hd,j,Nat.lt_succ_of_lt hj,hf⟩

lemma accumulate (H : Quiet δ br P fresh) {i n : ℕ} {w : List B} {a : ZMod q} (ha : a ≠ 0)
    (ht : Tiles δ br fresh a i w n) (l X Y r : List B)
    (hx : ∀ x ∈ X, Earlier δ fresh i a x) (hy : ∀ y ∈ Y, Earlier δ fresh i (-a) y)
    (hp : P (l ++ X ++ Y ++ w ++ r)) : X.length + n < q := by
  induction ht generalizing l X Y with
  | nil i =>
    rw [add_zero]
    exact H.short a ha l X (Y ++ r) (fun x h => (hx x h).1) (by simpa [List.append_assoc] using hp)
  | @zero i n z w hz ht ih =>
    obtain ⟨Y', _, hy', h⟩ := push_neutral H _ (earlier_stay H i (-a)) (l ++ X) Y (w ++ r)
      z hz hy (by simpa [List.append_assoc] using hp)
    rcases h with h|h
    · exact ih l X Y' (fun _ h => earlier_mono (hx _ h)) (fun _ h => earlier_mono (hy' _ h))
        (by simpa [List.append_assoc] using h)
    obtain ⟨X', he, hx', h⟩ := push_neutral H _ (earlier_stay H i a) l X (Y' ++ w ++ r)
      z hz hx (by simpa [List.append_assoc] using h)
    rw [← he]
    rcases h with h|h
    · exact ih l X' Y' (fun _ h => earlier_mono (hx' _ h)) (fun _ h => earlier_mono (hy' _ h))
        (by simpa [List.append_assoc] using h)
    exact ih (l ++ [z]) X' Y' (fun _ h => earlier_mono (hx' _ h))
      (fun _ h => earlier_mono (hy' _ h)) (by simpa [List.append_assoc] using h)
  | @pos i n x y w hfx hfy hd he ht ih =>
    have hh := push_fresh H i a (l ++ X) Y (y :: w ++ r) x hd hfx hy
      (by simpa [List.append_assoc] using hp)
    have hxx : ∀ z ∈ X ++ [x], Earlier δ fresh (i + 1) a z := by
      rw [List.forall_mem_append,List.forall_mem_singleton]
      exact ⟨fun _ h => earlier_mono (hx _ h), hd,i,Nat.lt_succ_self _,hfx⟩
    have hyy : ∀ z ∈ Y ++ [y], Earlier δ fresh (i + 1) (-a) z := by
      rw [List.forall_mem_append,List.forall_mem_singleton]
      exact ⟨fun _ h => earlier_mono (hy _ h), he,i,Nat.lt_succ_self _,hfy⟩
    have hb := ih l _ _ hxx hyy (by simpa [List.append_assoc] using hh)
    rw [List.length_append,List.length_singleton] at hb
    omega
  | @neg i n x y w _ _ ih1 ih2 =>
    rcases H.swap (l ++ X ++ Y) (w ++ r) x y (by simpa [List.append_assoc] using hp) with h|h
    · have hb := ih1 l X Y hx hy (by simpa [List.append_assoc] using h)
      omega
    exact ih2 l X Y hx hy (by simpa [List.append_assoc] using h)

inductive Frozen (δ : B → ZMod q) (br : B → B → B) (fresh : ℕ → B → Prop) :
    ℕ → List B → (ZMod q → ℕ) → Prop
  | nil (i) : Frozen δ br fresh i [] (fun _ => 0)
  | cons {i f x y w} (hx : fresh i x) (hy : fresh i y) (hd : δ x ≠ 0) (he : δ y = -δ x)
      (h : Frozen δ br fresh (i + 1) w f) : Frozen δ br fresh i (br x y :: w)
        (fun a => f a + if a = δ x then 1 else 0)

lemma freeze_list (H : Quiet δ br P fresh) (w l r : List B) (i : ℕ)
    (hi : i + w.length ≤ q * (2 * q)) (hw : ∀ z ∈ w, δ z = 0) (hp : P (l ++ w ++ r)) :
    ∃ (v : List B) (f : ZMod q → ℕ), Frozen δ br fresh i v f ∧
       P (l ++ v ++ r) ∧ (∑ a, f a) = w.length ∧ f 0 = 0 := by
  induction w generalizing i l with
  | nil => exact ⟨[],_,.nil _,hp,by simp,rfl⟩
  | cons z w ih =>
    rw [List.length_cons] at hi
    obtain ⟨x,y,hx,hy,hd,he,hp'⟩ := H.freeze i (by omega) l (w ++ r) z (hw _ (by simp))
      (by simpa [List.append_assoc] using hp)
    obtain ⟨v,f,hv,hp'',hs,h0⟩ := ih (l ++ [br x y]) (i + 1) (by omega)
      (fun z' hz' => hw _ (by simp [hz'])) (by simpa [List.append_assoc] using hp')
    exact ⟨_,_,.cons hx hy hd he hv, by simpa [List.append_assoc] using hp'',
      by simp [Finset.sum_add_distrib,hs], by simp [h0,Ne.symm hd]⟩

lemma orient (H : Quiet δ br P fresh) (a : ZMod q) {i w f}
    (hf : Frozen δ br fresh i w f) (l r : List B) (hp : P (l ++ w ++ r)) :
    ∃ (v : List B) (m n : ℕ), Tiles δ br fresh a i v m ∧ Tiles δ br fresh (-a) i v n ∧
      m + n = f a ∧ P (l ++ v ++ r) := by
  induction hf generalizing l with
  | nil => exact ⟨[],0,0,.nil _,.nil _,rfl,hp⟩
  | @cons i f x y w hx hy hd he hw ih =>
    have hxy : δ (br x y) = 0 := by rw [H.deg,he,add_neg_cancel]
    by_cases ha : a = δ x
    · have hyx : δ (br y x) = 0 := by rw [H.deg,he,neg_add_cancel]
      have hd' : δ y = -a := by rw [ha,he]
      have he' : δ x = - -a := by rw [neg_neg,ha]
      rcases H.expand l (w ++ r) x y (by simpa [List.append_assoc] using hp) with h|h
      · obtain ⟨v,m,n,h1,h2,hm,hv⟩ := ih (l ++ [x,y]) (by simpa [List.append_assoc] using h)
        refine ⟨_,_,_,.pos hx hy ha.symm hd' h1,
          .neg (.pos hy hx hd' he' h2) (.zero hxy h2), ?_, by simpa [List.append_assoc] using hv⟩
        simp only [ite_eq_left ha]; omega
      · obtain ⟨v,m,n,h1,h2,hm,hv⟩ := ih (l ++ [y,x]) (by simpa [List.append_assoc] using h)
        refine ⟨_,_,_,.neg (.pos hx hy ha.symm hd' h1) (.zero hyx h1),
          .pos hy hx hd' he' h2, ?_,by simpa [List.append_assoc] using hv⟩
        simp only [ite_eq_left ha]; omega
    · obtain ⟨v,m,n,h1,h2,hm,hv⟩ := ih (l ++ [br x y]) (by simpa [List.append_assoc] using hp)
      exact ⟨_,_,_,.zero hxy h1,.zero hxy h2,by simp [ha,hm],by simpa [List.append_assoc] using hv⟩

theorem quiet_zero_run (H : Quiet δ br P fresh) (l w r : List B)
    (hw : ∀ z ∈ w, δ z = 0) (hp : P (l ++ w ++ r)) (h : w.length = q * (2 * q)) : False := by
  obtain ⟨v,f,hf,hv,hs,h0⟩ := freeze_list H w l r 0 (by omega) hw hp
  have lt (a : ZMod q) : f a < 2 * q := by
    by_cases ha : a = 0
    · rw [ha,h0]; exact Nat.mul_pos (by decide) (Fact.out : q.Prime).pos
    obtain ⟨t,m,n,h1,h2,hm,ht⟩ := orient H a hf l r hv
    have h3 := accumulate H ha h1 l [] [] r (by simp) (by simp) (by simpa using ht)
    have h4 := accumulate H (neg_ne_zero.mpr ha) h2 l [] [] r (by simp) (by simp)
      (by simpa using ht)
    simp only [List.length_nil, zero_add] at h3 h4
    omega
  have hh : ∑ a, f a < ∑ _a : ZMod q, 2 * q :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ => lt a)
  simp [hs, h, ZMod.card] at hh

def Avoids (δ : B → ZMod q) (P : List B → Prop) :=
  ∀ w, P w → ∃ s : ZMod q, ∀ i ≤ w.length, s + ((w.take i).map δ).sum ≠ 0

lemma Avoids.short (h : Avoids δ P) (a : ZMod q) (ha : a ≠ 0) (l w r : List B)
    (hw : ∀ x ∈ w, δ x = a) (hp : P (l ++ w ++ r)) : w.length < q := by
  by_contra! hlen
  obtain ⟨s, hs⟩ := h _ hp
  let t := s + (l.map δ).sum
  let i := (-t / a).val
  have hi : i ≤ w.length := (ZMod.val_lt _).le.trans hlen
  have hne := hs (l.length + i) (by simp; omega)
  rw [List.append_assoc,List.take_add,List.take_left,List.drop_left,
    List.take_append_of_le_length hi,List.map_append,List.sum_append,← add_assoc] at hne
  have he : (w.take i).map δ = List.replicate i a := by
    apply List.ext_getElem
    · simp [hi]
    · intro j hj hj'
      rw [List.getElem_map,List.getElem_replicate]
      exact hw _ (List.mem_of_mem_take (List.getElem_mem _))
  apply hne
  rw [he,List.sum_replicate,nsmul_eq_mul]
  change t + (((-t/a).val : ℕ) : ZMod q) * a = 0
  rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ ha, add_neg_cancel]

/- This ordering puts the neutral colour last. -/
def code (a : ZMod q) : Fin q := ⟨(a - 1).val, ZMod.val_lt _⟩

def readColour (a : Fin q) : ZMod q := (a.val : ZMod q) + 1

@[simp] lemma read_code (a : ZMod q) : readColour (code a) = a := by
  simp [readColour,code]

lemma zero_last (a b : Fin q) (ha : readColour a = 0) (hb : readColour b ≠ 0) : b < a := by
  have hq := (Fact.out : q.Prime).pos
  have hx : (a.val + 1) % q = 0 := by
    rw [← ZMod.val_natCast,Nat.cast_add,Nat.cast_one,← readColour,ha,ZMod.val_zero]
  have he : a.val + 1 = q := by
    have hd := Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mod_eq_zero hx)
    omega
  have hne : b ≠ a := by rintro rfl; contradiction
  omega

lemma walks_of_runs (h : Avoids δ P) (D : ℕ)
    (hz : ∀ l w r, (∀ x ∈ w, δ x = 0) → P (l ++ w ++ r) → w.length = D → False) :
    Walks readColour (fun b => code (δ b)) P D := by
  intro w hw
  obtain ⟨s, hs⟩ := h w hw
  let x : ℕ → Fin q := fun i => if h : i < w.length then code (δ w[i]) else code 0
  have hx (i) (hi : i < w.length) : x i = code (δ w[i]) := dite_eq_left hi
  refine ⟨x,fun i => s + ((w.take i).map δ).sum,?_,?_,hs,?_⟩
  · apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      rw [List.getElem_map]
      simp [block,hx i (by simpa using h₁)]
  · intro i hi
    dsimp only
    rw [List.take_succ_eq_append_getElem hi,List.map_append,List.sum_append,hx i hi,read_code]
    simp [add_assoc]
  · intro i hi
    by_contra! hm
    let v := (w.drop i).take D
    apply hz (w.take i) v ((w.drop i).drop D) _ _ _
    · intro y hy
      obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hy
      change k < ((w.drop i).take D).length at hk
      have hk' := hk
      rw [List.length_take,List.length_drop] at hk'
      have hh := hm k (by omega)
      rw [hx _ (by omega),read_code] at hh
      simpa [v] using hh
    · simpa [v,List.append_assoc] using hw
    · simp [v]; omega

theorem quiet_bound (q : ℕ) [Fact q.Prime] :
    ∃ N : ℕ, ∀ (B : Type) (δ : B → ZMod q) (br : B → B → B) (P : List B → Prop)
      (fresh : ℕ → B → Prop), Quiet δ br P fresh → Avoids δ P → ∀ w, P w → w.length ≤ N := by
  obtain ⟨N,hn⟩ := action_bound (readColour (q := q)) zero_last (q * (2 * q))
  refine ⟨N,fun B δ br P f H h => hn B (fun b => code (δ b)) br P ?_ H.toRules
    (walks_of_runs h _ (quiet_zero_run H))⟩
  intro x y
  simp [H.deg]

def act (br : B → B → B) (x : B) (w : List B) := w.foldl br x

@[simp] lemma act_nil (br : B → B → B) (x : B) : act br x [] = x := rfl
@[simp] lemma act_cons (br : B → B → B) (x y : B) (w : List B) :
    act br x (y :: w) = act br (br x y) w := rfl
lemma act_append (br : B → B → B) (x : B) (l r : List B) :
    act br x (l ++ r) = act br (act br x l) r := List.foldl_append

/- Homogeneous letters, with the consequences of skew symmetry and Jacobi
needed for nonvanishing. -/
structure Calculus (δ : B → ZMod q) (br : B → B → B) (nz : B → Prop) : Prop where
  deg : ∀ x y, δ (br x y) = δ x + δ y
  left : ∀ x y, nz (br x y) → nz x
  skew : ∀ x y w, nz (act br (br x y) w) → nz (act br (br y x) w)
  rules : ∀ x, Rules (fun v => nz (act br x v)) br

variable {nz : B → Prop}

lemma Calculus.first (H : Calculus δ br nz) (x : B) (w : List B)
    (h : nz (act br x w)) : nz x := by
  induction w generalizing x with
  | nil => exact h
  | cons y w ih => exact H.left x y (ih _ h)

lemma Calculus.act_degree (H : Calculus δ br nz) (x : B) (w : List B) :
    δ (act br x w) = δ x + (w.map δ).sum := by
  induction w generalizing x with
  | nil => simp
  | cons y w ih => simp only [act_cons,ih,H.deg,List.map_cons,List.sum_cons,add_assoc]

/- Each derivation in a nonzero product on a bracket can be assigned to one
of its two entries. -/
lemma distribute (H : Calculus δ br nz) (x y : B) (w : List B) (hp : nz (act br (br x y) w)) :
    ∃ u v : List B, u ⊆ w ∧ v ⊆ w ∧ u.length + v.length = w.length ∧
      nz (act br x u) ∧ nz (act br y v) := by
  induction w generalizing x y with
  | nil => exact ⟨[],[],List.Subset.refl _,List.Subset.refl _,rfl,
      H.left _ _ hp, H.left _ _ (H.skew _ _ [] hp)⟩
  | cons z w ih =>
    rcases (H.rules x).swap [] w y z hp with h|h
    · obtain ⟨u,v,hu,hv,he,h1,h2⟩ := ih (br x z) y h
      exact ⟨z::u,v,List.cons_subset_cons _ hu,List.subset_cons_of_subset _ hv,
        by simp; omega,h1,h2⟩
    · obtain ⟨u,v,hu,hv,he,h1,h2⟩ := ih x (br y z) h
      exact ⟨u,z::v,List.subset_cons_of_subset _ hu,List.cons_subset_cons _ hv,
        by simp; omega,h1,h2⟩

/- For a neutral element tested against finitely many letters, a nonzero
product can be witnessed on a pair whose entries each avoid the zero degree
under a local collection of operators, admitting fresh neutral replacements. -/
def Witnesses (δ : B → ZMod q) (br : B → B → B) (nz : B → Prop) : Prop :=
  ∀ (z : B) (w : List B), δ z = 0 → nz (act br z w) →
    ∃ x y, nz (act br (br x y) w) ∧ ∀ t, t = x ∨ t = y →
      ∃ (C : Type) (f : C → B) (op : C → C → C) (fresh : ℕ → C → Prop),
        (∀ a ∈ w, a ∈ Set.range f) ∧
        Quiet (δ ∘ f) op (fun v => nz (act br t (v.map f))) fresh ∧
        (∀ v : List C, nz (act br t (v.map f)) → δ (act br t (v.map f)) ≠ 0)

def QBound (q : ℕ) [Fact q.Prime] (N : ℕ) : Prop :=
  ∀ (B : Type) (δ : B → ZMod q) (br : B → B → B) (P : List B → Prop)
    (fresh : ℕ → B → Prop), Quiet δ br P fresh → Avoids δ P → ∀ w, P w → w.length ≤ N

lemma neutral_bound {N : ℕ} (hb : QBound q N) (H : Calculus δ br nz)
    (hw : Witnesses δ br nz) (z : B) (w : List B) (hz : δ z = 0)
    (hp : nz (act br z w)) : w.length ≤ 2 * N := by
  obtain ⟨x,y,hxy,h⟩ := hw z w hz hp
  have bound (t) (ht : t = x ∨ t = y) (u : List B) (hu : u ⊆ w) (hh : nz (act br t u)) :
      u.length ≤ N := by
    obtain ⟨C,f,op,fresh,hs,HQ,hA⟩ := h t ht
    have lift (s : List B) (hsub : s ⊆ w) : ∃ v : List C, v.map f = s := by
      induction s with
      | nil => exact ⟨[],rfl⟩
      | cons b s ih =>
        obtain ⟨a,rfl⟩ := hs b (hsub (by simp))
        obtain ⟨v,rfl⟩ := ih (fun _ h => hsub (by simp [h]))
        exact ⟨a::v,rfl⟩
    obtain ⟨v,rfl⟩ := lift u hu
    rw [List.length_map]
    refine hb _ _ _ _ _ HQ ?_ v hh
    intro l hl
    refine ⟨δ t, fun i _ => ?_⟩
    have hpre := H.first (act br t ((l.take i).map f)) ((l.drop i).map f) (by
      rw [← act_append,← List.map_append,List.take_append_drop]; exact hl)
    have he := hA _ hpre
    rw [H.act_degree,List.map_map] at he
    exact he
  obtain ⟨u,v,hu,hv,he,hu',hv'⟩ := distribute H x y w hxy
  have := bound x (.inl rfl) u hu hu'
  have := bound y (.inr rfl) v hv hv'
  omega

/- Peel off a terminal segment of the word. In the remaining product no
prefix or single letter can have degree zero. -/
theorem full_bound {N : ℕ} (hb : QBound q N) (H : Calculus δ br nz)
    (hw : Witnesses δ br nz) (x : B) (w : List B) (hp : nz (act br x w)) :
    w.length ≤ 3 * N + 1 := by
  let P (u : List B) := ∃ v : List B, 2 * N < v.length ∧ nz (act br x (u ++ v))
  have hr : Rules P br := by
    constructor
    · intro l r a b h
      obtain ⟨v,hv,hv'⟩ := h
      rcases (H.rules x).swap l (r ++ v) a b (by simpa [List.append_assoc] using hv') with h|h
      · exact .inl ⟨v,hv,by simpa [List.append_assoc] using h⟩
      exact .inr ⟨v,hv,by simpa [List.append_assoc] using h⟩
    · intro l r a b h
      obtain ⟨v,hv,hv'⟩ := h
      rcases (H.rules x).expand l (r ++ v) a b (by simpa [List.append_assoc] using hv') with h|h
      · exact .inl ⟨v,hv,by simpa [List.append_assoc] using h⟩
      exact .inr ⟨v,hv,by simpa [List.append_assoc] using h⟩
  have hA : Avoids δ P := by
    rintro u ⟨v,hv,hh⟩
    refine ⟨δ x,fun i _ he => ?_⟩
    rw [← H.act_degree] at he
    have hl := neutral_bound hb H hw _ (u.drop i ++ v) he (by
      rw [← act_append,← List.append_assoc,List.take_append_drop]; exact hh)
    rw [List.length_append] at hl; omega
  have hQ : Quiet δ br P (fun _ _ => False) := by
    refine ⟨hr,H.deg,by simp,by simp,?_,hA.short⟩
    rintro _ _ l r z hz ⟨v,hv,hh⟩
    have hact : nz (act br (br (act br x l) z) (r ++ v)) := by
      simpa [List.append_assoc,act_append] using hh
    have hl := neutral_bound hb H hw z (_ :: r ++ v) hz (H.skew _ _ _ hact)
    simp only [List.length_cons,List.length_append] at hl
    omega
  by_cases hle : w.length ≤ 2 * N
  · omega
  let k := w.length - (2 * N+1)
  have h := hb _ _ _ _ _ hQ hA (w.take k)
    ⟨w.drop k,by rw [List.length_drop]; unfold k; omega,by rw [List.take_append_drop]; exact hp⟩
  rw [List.length_take] at h
  unfold k at h
  omega

/- This operator can be expanded into a product of generators without
changing its total colour, in any nonvanishing context. -/
def Generated (δ : B → ZMod q) (br : B → B → B) (nz : B → Prop) (F : Finset B) (z : B) :=
  ∀ x l r, nz (act br x (l ++ [z] ++ r)) →
    ∃ v : List B, (∀ y ∈ v, y ∈ F) ∧ (v.map δ).sum = δ z ∧ nz (act br x (l ++ v ++ r))

def Detached (δ : B → ZMod q) (br : B → B → B) (nz : B → Prop) (F : Finset B) (x : B) :=
  ∀ v : List B, (∀ y ∈ v, y ∈ F) → nz (act br x v) → δ (act br x v) ≠ 0

lemma gen_mem {F : Finset B} {x} (h : x ∈ F) : Generated δ br nz F x := by
  exact fun _ _ _ hp => ⟨[x], by simpa, by simp,hp⟩

lemma gen_mono {F E : Finset B} {x} (hs : F ⊆ E) (h : Generated δ br nz F x) :
    Generated δ br nz E x := by
  intro t l r hp
  obtain ⟨v,hv,he,hp'⟩ := h t l r hp
  exact ⟨v,fun _ hy => hs (hv _ hy),he,hp'⟩

lemma expand_two {F : Finset B} {a b : B} (ha : Generated δ br nz F a)
    (hb : Generated δ br nz F b) (x l r) (hp : nz (act br x (l ++ [a, b] ++ r))) :
    ∃ v : List B, (∀ y ∈ v, y ∈ F) ∧ (v.map δ).sum = δ a + δ b ∧ nz (act br x (l ++ v ++ r)) := by
  obtain ⟨v,hv,he,hv'⟩ := ha x l (b :: r) (by simpa [List.append_assoc] using hp)
  obtain ⟨w,hw,hf,hw'⟩ := hb x (l ++ v) r (by simpa [List.append_assoc] using hv')
  exact ⟨v ++ w,List.forall_mem_append.mpr ⟨hv,hw⟩,by rw [List.map_append,List.sum_append,he,hf],
    by simpa [List.append_assoc] using hw'⟩

lemma gen_br (H : Calculus δ br nz) {F : Finset B} {a b : B} (ha : Generated δ br nz F a)
    (hb : Generated δ br nz F b) : Generated δ br nz F (br a b) := by
  intro x l r hp
  rw [H.deg]
  rcases (H.rules x).expand l r a b hp with h|h
  · exact expand_two ha hb x l r h
  rw [add_comm]
  exact expand_two hb ha x l r h

lemma expand_all {F : Finset B} {x : B} (l w : List B) (hw : ∀ y ∈ w, Generated δ br nz F y)
    (hp : nz (act br x (l ++ w))) :
    ∃ v : List B, (∀ y ∈ v, y ∈ F) ∧ (v.map δ).sum = (w.map δ).sum ∧ nz (act br x (l ++ v)) := by
  induction w generalizing l with
  | nil => exact ⟨[], by simp, rfl, hp⟩
  | cons y w ih =>
    obtain ⟨v,hv,he,hv'⟩ := hw y (by simp) x l w (by simpa [List.append_assoc] using hp)
    obtain ⟨t,ht,hf,ht'⟩ := ih (l ++ v) (fun _ h => hw _ (by simp [h])) hv'
    exact ⟨v ++ t,List.forall_mem_append.mpr ⟨hv,ht⟩,
      by simp only [List.map_append,List.sum_append,he,hf,List.map_cons,List.sum_cons],
      by simpa only [List.append_assoc] using ht'⟩

lemma detached_generated (H : Calculus δ br nz) {F : Finset B} {x : B}
    (hd : Detached δ br nz F x) (v : List B) (hv : ∀ y ∈ v, Generated δ br nz F y)
    (hp : nz (act br x v)) : δ (act br x v) ≠ 0 := by
  obtain ⟨t,ht,he,hp'⟩ := expand_all (x := x) [] v hv hp
  have h := hd _ ht hp'
  rw [H.act_degree,he] at h
  rwa [H.act_degree]

/- One step of the graded centralizer construction. `S` is a finite list of
representatives, not necessarily closed under brackets. -/
def Seeds (δ : B → ZMod q) (br : B → B → B) (nz : B → Prop) (F S : Finset B) : Prop :=
  (∀ x ∈ S, Detached δ br nz F x) ∧
    ∀ z w, δ z = 0 → nz (act br z w) →
      ∃ x ∈ S, ∃ y ∈ S, δ x ≠ 0 ∧ δ y = -δ x ∧ nz (act br (br x y) w)

def Rich (δ : B → ZMod q) (br : B → B → B) (nz : B → Prop) (m : ℕ) : Prop :=
  (∃ F : Finset B, F.card ≤ m ∧ ∀ z, δ z = 0 → z ∈ F) ∧
  (∀ x w, nz (act br x w) → w.length ≤ m) ∧
  ∀ F : Finset B, F.card ≤ (q * (2 * q) + 2) * m → ∃ S : Finset B, S.card ≤ m ∧ Seeds δ br nz F S

lemma tower {m : ℕ} (hR : Rich δ br nz m) (F : Finset B) (hF : F.card ≤ 2 * m) :
    ∃ U S : ℕ → Finset B, U 0 = F ∧ Monotone U ∧
      ∀ i ≤ q * (2 * q), S i ⊆ U (i+1) ∧ Seeds δ br nz (U i) (S i) := by
  classical
  have get : ∀ E : Finset B, ∃ S : Finset B, S.card ≤ m ∧
      (E.card ≤ (q * (2 * q) + 2) * m → Seeds δ br nz E S) := by
    intro E
    by_cases he : E.card ≤ (q * (2 * q) + 2) * m
    · obtain ⟨S,hs,hh⟩ := hR.2.2 E he
      exact ⟨S,hs,fun _ => hh⟩
    exact ⟨∅,by simp,fun h => (he h).elim⟩
  choose Z hZ using get
  let U : ℕ → Finset B := Nat.rec F (fun _ s => s ∪ Z s)
  have he (i : ℕ) : U (i+1) = U i ∪ Z (U i) := rfl
  have hc (i : ℕ) : (U i).card ≤ (i+2)*m := by
    induction i with
    | zero => exact hF
    | succ i ih =>
      rw [he,show i + 1 + 2 = (i+2)+1 by omega,Nat.succ_mul]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih (hZ _).1)
  refine ⟨U,fun i => Z (U i),rfl,monotone_nat_of_le_succ (fun i => ?_),fun i hi => ?_⟩
  · rw [he]; exact Finset.subset_union_left
  · exact ⟨Finset.subset_union_right,(hZ _).2 ((hc i).trans (Nat.mul_le_mul_right _ (by omega)))⟩

lemma rich_witnesses {m : ℕ} (H : Calculus δ br nz) (hR : Rich δ br nz m) :
    Witnesses δ br nz := by
  classical
  intro z w hz hp
  obtain ⟨E,hE,h0⟩ := hR.1
  let F := E ∪ w.toFinset
  have hF : F.card ≤ 2*m := by
    have := w.toFinset_card_le
    have := hR.2.1 z w hp
    apply (Finset.card_union_le _ _).trans
    omega
  obtain ⟨U,S,hu,hmono,hs⟩ := tower hR F hF
  let D := q * (2 * q)
  have he (i : ℕ) : F ⊆ U i := hu ▸ hmono (Nat.zero_le i)
  have hzero (i : ℕ) (x) (hx : δ x = 0) : x ∈ U i := he i (Finset.mem_union_left _ (h0 x hx))
  obtain ⟨x,hx,y,hy,_,_,hxy⟩ := (hs D le_rfl).2.2 z w hz hp
  refine ⟨x,y,hxy,?_⟩
  intro t ht
  have ht' : t ∈ S D := by rcases ht with rfl|rfl <;> assumption
  have hdt := (hs D le_rfl).2.1 t ht'
  let C := {b : B // Generated δ br nz (U D) b}
  let f : C → B := Subtype.val
  let op : C → C → C := fun a b => ⟨br a.val b.val,gen_br H a.property b.property⟩
  let fr (i : ℕ) (b : C) := Detached δ br nz (U i) b.val ∧ Generated δ br nz (U (i+1)) b.val
  let P (v : List C) := nz (act br t (v.map f))
  have avoids (v : List C) (hv : P v) : δ (act br t (v.map f)) ≠ 0 := by
    refine detached_generated H hdt _ ?_ hv
    intro b hb
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
    exact a.property
  have hA : Avoids (δ ∘ f) P := by
    intro v hv
    refine ⟨δ t,fun i _ => ?_⟩
    have hp' : P (v.take i) := H.first _ ((v.drop i).map f) (by
      rw [← act_append,← List.map_append,List.take_append_drop]; exact hv)
    have han := avoids _ hp'
    rw [H.act_degree,List.map_map] at han
    exact han
  refine ⟨C,f,op,fr,?_,?_,avoids⟩
  · intro a ha
    exact ⟨⟨a,gen_mem (he D (Finset.mem_union_right _ (List.mem_toFinset.mpr ha)))⟩,rfl⟩
  refine ⟨⟨?_,?_⟩,fun a b => H.deg _ _,?_,?_,?_,hA.short⟩
  · intro l r a b h
    simpa [P,List.map_append,f,op] using (H.rules t).swap (l.map f) (r.map f) (f a) (f b)
      (by simpa [List.map_append,f] using h)
  · intro l r a b h
    simpa [P,List.map_append,f,op] using (H.rules t).expand (l.map f) (r.map f) (f a) (f b)
      (by simpa [List.map_append,f,op] using h)
  · intro i a b h hb
    refine ⟨?_,gen_br H h.2 (gen_mem (hzero _ _ hb))⟩
    intro v hv hv'
    apply h.1 (b.val :: v) _ hv'
    exact List.forall_mem_cons.mpr ⟨hzero _ _ hb,hv⟩
  · intro i j a b hij ha hb hd l r h
    have hbr : nz (br a.val b.val) := by
      have h' : nz (act br (br (act br t (l.map f)) (br a.val b.val)) (r.map f)) := by
        simpa [List.map_append,act_append,f,op] using h
      exact H.first _ (_ :: r.map f) (H.skew (act br t (l.map f)) (br a.val b.val) (r.map f) h')
    have hcontra := detached_generated H hb.1 [a.val]
      (List.forall_mem_singleton.mpr (gen_mono (hmono hij) ha.2)) (H.skew _ _ [] hbr)
    apply hcontra
    rw [act_cons,act_nil,H.deg,add_comm]; exact hd
  · intro i hi l r b hb h
    have h' : nz (act br (br (act br t (l.map f)) b.val) (r.map f)) := by
      simpa [List.map_append,act_append,f] using h
    obtain ⟨a',ha',b',hb',hd,hee,hp'⟩ := (hs i hi.le).2.2 b.val
      (act br t (l.map f) :: r.map f) hb (H.skew _ _ _ h')
    have hg (v) (hv : v ∈ S i) : Generated δ br nz (U D) v :=
      gen_mem (hmono (show i+1 ≤ D from hi) ((hs i hi.le).1 hv))
    refine ⟨⟨a',hg _ ha'⟩,⟨b',hg _ hb'⟩,⟨(hs i hi.le).2.1 _ ha', gen_mem ((hs i hi.le).1 ha')⟩,
      ⟨(hs i hi.le).2.1 _ hb',gen_mem ((hs i hi.le).1 hb')⟩,hd,hee,?_⟩
    simpa [List.map_append,act_append,f,op] using
      H.skew (br a' b') (act br t (l.map f)) (r.map f) hp'

end PrimeWords

namespace MathlibExt.GroupTheory.AlmostRegularAutomorphismPGroupKourovka8Problem81Wanted

@[expose] public section

/-- Kourovka 8.81(b) (B. Hartley): there are functions `c` and `f` such that, for primes `p ≠ q`,
every finite `p`-group `G` with an automorphism `α` of order `q` having at most `n` fixed points has
a subgroup of nilpotency class at most `c q` and index at most `f n q`. -/
def boundedClassSubgroupBoundedIndex : Prop :=
  ∃ (c : ℕ → ℕ) (f : ℕ → ℕ → ℕ), ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
    ∀ (G : Type) [Group G] [Finite G], IsPGroup p G → ∀ α : MulAut G, orderOf α = q →
      ∀ n : ℕ, Nat.card {g : G // α g = g} ≤ n →
        ∃ H : Subgroup G, Subgroup.upperCentralSeries H (c q) = ⊤ ∧ H.index ≤ f n q

end

open Subgroup QuotientGroup
open scoped commutatorElement

variable {G : Type} [Group G]

abbrev series (G : Type) [Group G] := (⊤ : Subgroup G).lowerCentralSeries

def Stable (a : MulAut G) (H : Subgroup G) := ∀ x ∈ H, a x ∈ H

def Drop (a : MulAut G) (c b : ℕ) : Prop :=
  ∃ H : Subgroup G, Stable a H ∧ H.index ≤ b ∧
    ∃ i ≤ c, ∃ x ∈ series G i, a x = x ∧ x ∉ H.lowerCentralSeries i

/- Only test groups of class exactly `c+1`, with no fixed generators. -/
def LocalStep (q c n b : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ q → ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
    ∀ a : MulAut G, a ^ q = 1 → Nat.card {x : G // a x = x} ≤ n →
    series G (c + 1) = ⊥ → series G c ≠ ⊥ →
    (∀ x : G, a x = x → x ∈ series G 1) → Drop a c b

variable {q p c n b : ℕ} [Finite G]

omit [Finite G] in
lemma pow_on {X : Type} (a : MulAut G) (d : X → X) (f : X → G)
    (hf : ∀ x, f (d x) = a (f x)) (k : ℕ) (x : X) :
    f (d^[k] x) = (a^k) (f x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', hf, ih, pow_succ']; rfl

omit [Finite G] in
lemma pow_over {Y : Type} [Group Y] (a : MulAut G) (d : MulAut Y) (f : G → Y)
    (hf : ∀ x, d (f x) = f (a x)) (k : ℕ) (x : G) :
    (d^k) (f x) = f ((a^k) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    exact (congrArg d ih).trans (hf _)

lemma lift_fixed {Y : Type} [Group Y] (hq : q.Prime) (hp : p.Prime)
    (hpq : p ≠ q) (hG : IsPGroup p G) (a : MulAut G) (ha : a ^ q = 1)
    (f : G →* Y) (hf : Function.Surjective f) (y : Y)
    (hy : ∀ x, f x = y → f (a x) = y) : ∃ x, a x = x ∧ f x = y := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let X := {x : G // f x = y}
  let : Fintype X := Fintype.ofFinite _
  let d : X → X := fun x => ⟨a x.val, hy _ x.property⟩
  have hd : d^[q^1] = id := by
    rw [pow_one]
    funext x
    apply Subtype.ext
    exact (pow_on a d Subtype.val (fun _ => rfl) q x).trans (by rw [ha]; rfl)
  have hm := Equiv.Perm.card_fixedPoints_modEq hd
  obtain ⟨u, hu⟩ := hf y
  let e : X ≃ f.ker :=
    { toFun := fun x => ⟨x.val / u, by rw [MonoidHom.mem_ker, map_div, hu, x.property, div_self']⟩
      invFun := fun z => ⟨z.val * u, by rw [map_mul, MonoidHom.mem_ker.mp z.property, one_mul, hu]⟩
      left_inv := fun x => Subtype.ext (div_mul_cancel _ _)
      right_inv := fun z => Subtype.ext (mul_div_cancel_right _ _) }
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hG.to_subgroup f.ker)
  have hnd : ¬ q ∣ Fintype.card X := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e, hk]
    exact hq.coprime_iff_not_dvd.mp (((Nat.coprime_primes hp hq).mpr hpq).symm.pow_right k)
  have hpos : Fintype.card (Function.fixedPoints d) ≠ 0 := by
    intro h
    rw [h] at hm
    exact hnd (Nat.modEq_zero_iff_dvd.mp hm)
  obtain ⟨x, hx⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hpos)
  exact ⟨x.val, congrArg Subtype.val (show d x = x from hx), x.property⟩

omit [Finite G] in
lemma series_map {Y : Type} [Group Y] (f : G →* Y) (hf : Function.Surjective f) (i : ℕ) :
    (series G i).map f = series Y i := by
  rw [series, map_lowerCentralSeries, map_top_of_surjective f hf]

omit [Finite G] in
lemma series_quot_bot (i : ℕ) : series (G ⧸ series G i) i = ⊥ := by
  rw [← series_map (mk' (series G i)) mk_surjective, eq_bot_iff]
  rintro _ ⟨x, hx, rfl⟩
  exact (QuotientGroup.eq_one_iff x).mpr hx

lemma stable_quotient_data (hq : q.Prime) (hp : p.Prime) (hpq : p ≠ q) (hG : IsPGroup p G)
    (a : MulAut G) (ha : a ^ q = 1) (N : Subgroup G) [N.Normal] (hs : Stable a N) :
    ∃ d : MulAut (G ⧸ N), d ^ q = 1 ∧ (∀ x : G, d ↑x = ↑(a x)) ∧
      (∀ y, d y = y → ∃ x : G, a x = x ∧ (x : G ⧸ N) = y) ∧
      Nat.card {y // d y = y} ≤ Nat.card {x // a x = x} := by
  have hmap : N.map a.toMonoidHom = N := by
    apply Subgroup.eq_of_le_of_card_ge
    · exact map_le_iff_le_comap.mpr (fun x hx => hs x hx)
    · exact (card_map_of_injective (f := a.toMonoidHom) a.injective).ge
  let d : MulAut (G ⧸ N) := QuotientGroup.congr N N a hmap
  have hd (x : G) : d (mk' N x) = mk' N (a x) := rfl
  have hl (y : G ⧸ N) (hy : d y = y) : ∃ x, a x = x ∧ mk' N x = y :=
    lift_fixed hq hp hpq hG a ha (mk' N) mk_surjective y
      (fun x hx => by rw [← hd, hx, hy])
  refine ⟨d, ?_, hd, hl, ?_⟩
  · ext y
    obtain ⟨x, rfl⟩ := (show Function.Surjective (mk' N) from mk_surjective) y
    rw [pow_over a d (mk' N) hd, ha]; rfl
  · apply Nat.card_le_card_of_surjective (fun x : {x // a x = x} =>
      (⟨mk' N x.val, by rw [hd, x.property]⟩ : {y // d y = y}))
    intro y
    obtain ⟨x, hx, he⟩ := hl y.val y.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩

omit [Finite G] in
lemma stable_series (a : MulAut G) (i : ℕ) : Stable a (series G i) :=
  fun _ hx => characteristic_iff_le_comap.mp (inferInstance : (series G i).Characteristic) a hx

lemma quotient_data (hq : q.Prime) (hp : p.Prime) (hpq : p ≠ q) (hG : IsPGroup p G)
    (a : MulAut G) (ha : a ^ q = 1) (i : ℕ) :
    ∃ d : MulAut (G ⧸ series G i), d ^ q = 1 ∧ (∀ x : G, d ↑x = ↑(a x)) ∧
      (∀ y, d y = y → ∃ x : G, a x = x ∧ (x : G ⧸ series G i) = y) ∧
      Nat.card {y // d y = y} ≤ Nat.card {x // a x = x} :=
  stable_quotient_data hq hp hpq hG a ha _ (stable_series a i)

omit [Finite G] in
lemma central_series (hc : series G 2 = ⊥) : series G 1 ≤ center G := by
  have h : ⁅series G 1, (⊤ : Subgroup G)⁆ = ⊥ := hc
  simpa only [coe_top, centralizer_univ] using commutator_eq_bot_iff_le_centralizer.mp h

omit [Finite G] in
lemma comm_right_central {z : G} (hz : z ∈ center G) (x y : G) :
    ⁅x * z, y⁆ = ⁅x, y⁆ := by
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev, mul_assoc x z y,
    ← mem_center_iff.mp hz y]
  group

omit [Finite G] in
lemma class_two_fixed (a : MulAut G) (hc : series G 2 = ⊥)
    (hi : ∀ x, x * a x ∈ series G 1) (z : G) (hz : z ∈ series G 1) : a z = z := by
  change z ∈ _root_.commutator G at hz
  rw [commutator_eq_closure] at hz
  induction hz using closure_induction with
  | one => exact map_one a
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  | inv x _ hx => rw [map_inv, hx]
  | mem z hz =>
    obtain ⟨x, y, rfl⟩ := hz
    have h (u v : G) : ⁅a u, v⁆ = ⁅u⁻¹, v⁆ := by
      simpa using comm_right_central (central_series hc (hi u)) u⁻¹ v
    have hxy : ⁅x,y⁆ ∈ center G :=
      central_series hc (commutator_mem_commutator (mem_top x) (mem_top y))
    rw [map_commutatorElement, h, ← commutatorElement_inv, h, commutatorElement_inv]
    calc
      ⁅x⁻¹, y⁻¹⁆ = (x * y)⁻¹ * ⁅x,y⁆ * (x * y) := by simp only [commutatorElement_def]; group
      _ = ⁅x,y⁆ := by rw [mem_center_iff.mp hxy]; group

lemma index_cen_bound (x : G) : (centralizer {x}).index ≤ Nat.card (series G 1) := by
  let C := centralizer ({x} : Set G)
  let f : G ⧸ C → series G 1 := fun y =>
    ⟨⁅y.out, x⁆, commutator_mem_commutator (mem_top _) (mem_top _)⟩
  rw [index_eq_card]
  apply Nat.card_le_card_of_injective f
  intro u v h
  have he : ⁅u.out, x⁆ = ⁅v.out, x⁆ := congrArg Subtype.val h
  have he' : u.out * x * u.out⁻¹ = v.out * x * v.out⁻¹ := mul_right_cancel he
  have hc : u.out⁻¹ * v.out ∈ C := by
    apply mem_centralizer_singleton_iff.mpr
    change u.out⁻¹ * v.out * x = x * (u.out⁻¹ * v.out)
    calc
      _ = u.out⁻¹ * (v.out * x * v.out⁻¹) * v.out := by group
      _ = _ := by rw [← he']; group
  exact (Quotient.out_eq u).symm.trans ((QuotientGroup.eq.mpr hc).trans (Quotient.out_eq v))

lemma small_centralizer (a : MulAut G) (hc : series G 2 = ⊥)
    (hi : ∀ x, x * a x ∈ series G 1) (hn : Nat.card {x // a x = x} ≤ n) :
    ∃ U : Subgroup G, Stable a U ∧ U.index ≤ (n ^ 2) ^ n ∧
      series G 1 ≤ ⁅centralizer (U : Set G), centralizer (U : Set G)⁆ := by
  classical
  have hcard : Nat.card (series G 1) ≤ n := by
    refine le_trans (Nat.card_le_card_of_injective
      (fun x : series G 1 => (⟨x.val, class_two_fixed a hc hi _ x.property⟩ : {x // a x = x}))
      (fun _ _ he => Subtype.ext (Subtype.mk.inj he))) hn
  let S := commutatorSet G
  let : Fintype S := Fintype.ofFinite _
  have hs : Fintype.card S ≤ n := by
    rw [← Nat.card_eq_fintype_card]
    exact le_trans (Nat.card_le_card_of_injective
      (fun x : S => (⟨x.val, by
        obtain ⟨x, u, v, rfl⟩ := x
        exact commutator_mem_commutator (mem_top _) (mem_top _)⟩ : series G 1))
      (fun _ _ he => Subtype.ext (Subtype.mk.inj he))) hcard
  choose r s hrs using (show ∀ z : S, ∃ x y : G, ⁅x,y⁆ = z.val from fun z => z.property)
  let F (z : S) := centralizer {r z} ⊓ centralizer {s z}
  let U := ⨅ z, F z
  refine ⟨U, ?_, ?_, ?_⟩
  · intro x hx
    have hcen := central_series hc (hi x)
    have hu : x * a x ∈ U := by
      apply mem_iInf.mpr
      intro z
      exact ⟨mem_centralizer_singleton_iff.mpr (mem_center_iff.mp hcen _).symm,
        mem_centralizer_singleton_iff.mpr (mem_center_iff.mp hcen _).symm⟩
    simpa using U.mul_mem (U.inv_mem hx) hu
  · have hn1 : 1 ≤ n := (Nat.card_pos (α := series G 1)).trans_le hcard
    calc
      U.index ≤ ∏ z, (F z).index := index_iInf_le F
      _ ≤ ∏ _z : S, n ^ 2 := by
        refine Finset.prod_le_prod fun z _ => index_inf_le.trans ?_
        rw [sq]
        exact Nat.mul_le_mul ((index_cen_bound _).trans hcard) ((index_cen_bound _).trans hcard)
      _ ≤ _ := by
        rw [Finset.prod_const, Finset.card_univ]
        exact Nat.pow_le_pow_right (Nat.one_le_pow _ _ hn1) hs
  · change _root_.commutator G ≤ _
    rw [commutator_eq_closure, closure_le]
    intro z hz
    let w : S := ⟨z, hz⟩
    change w.val ∈ _
    rw [← hrs w]
    apply commutator_mem_commutator
    · exact mem_centralizer_iff.mpr fun x hx =>
        (mem_centralizer_singleton_iff.mp ((mem_iInf.mp hx w).1)).eq
    · exact mem_centralizer_iff.mpr fun x hx =>
        (mem_centralizer_singleton_iff.mp ((mem_iInf.mp hx w).2)).eq

omit [Finite G] in
lemma rotate_central (R K : Subgroup G) (h : ⁅R, K⁆ ≤ center G) :
    ⁅R, R⁆ ≤ centralizer (K : Set G) := by
  have h' : ⁅⁅R, K⁆, R⁆ = ⊥ := by
    apply commutator_eq_bot_iff_le_centralizer.mpr
    exact h.trans (by rw [← centralizer_univ]; exact centralizer_le (Set.subset_univ _))
  exact commutator_eq_bot_iff_le_centralizer.mp
    (commutator_commutator_eq_bot_of_rotate h' (by rwa [commutator_comm K R]))

omit [Finite G] in
lemma transfer_central {Y : Type} [Group Y] (f : G →* Y) (hf : Function.Surjective f)
    (hk : f.ker ≤ center G) (U : Subgroup Y)
    (hu : series Y 1 ≤ ⁅centralizer (U : Set Y), centralizer (U : Set Y)⁆) :
    series G 1 ≤ centralizer (U.comap f : Set G) := by
  let R := (centralizer (U : Set Y)).comap f
  have hR : R.map f = centralizer (U : Set Y) := map_comap_eq_self_of_surjective hf _
  have hr : ⁅R,U.comap f⁆ ≤ center G := by
    apply le_trans _ hk
    rw [← Subgroup.map_eq_bot_iff, map_commutator, hR, map_comap_eq_self_of_surjective hf,
      commutator_eq_bot_iff_le_centralizer]
  have hle := rotate_central R (U.comap f) hr
  rw [← series_map f hf, ← hR, ← map_commutator] at hu
  intro x hx
  obtain ⟨y, hy, he⟩ := hu (mem_map.mpr ⟨x, hx, rfl⟩)
  have hz : x / y ∈ center G := hk (by rw [MonoidHom.mem_ker, map_div, he, div_self'])
  have hz' : x / y ∈ centralizer (U.comap f : Set G) :=
    mem_centralizer_iff.mpr fun z _ => mem_center_iff.mp hz z
  simpa using (centralizer (U.comap f : Set G)).mul_mem hz' (hle hy)

lemma inv_mod_comm (hp : p.Prime) (hpq : p ≠ 2) (hG : IsPGroup p G)
    (a : MulAut G) (ha : a ^ 2 = 1) (hfix : ∀ x, a x = x → x ∈ series G 1)
    (x : G) : x * a x ∈ series G 1 := by
  let f := mk' (series G 1)
  have hcomm : f (a x) * f x = f x * f (a x) := by
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (commutator_mem_commutator (mem_top _) (mem_top _))
  have hax : a (a x) = x := by
    change (a*a) x = x
    rw [← sq, ha]; rfl
  obtain ⟨d, _, hd, hl, _⟩ := quotient_data Nat.prime_two hp hpq hG a ha 1
  have he : d (f (x * a x)) = f (x * a x) := by
    change d ↑(x * a x) = _
    rw [hd, map_mul, hax]
    change f (a x * x) = f _
    rw [map_mul, map_mul, hcomm]
  obtain ⟨y, hy, hy'⟩ := hl _ he
  exact (QuotientGroup.eq_one_iff _).mp
    (hy'.symm.trans ((QuotientGroup.eq_one_iff y).mpr (hfix y hy)))

omit [Finite G] in
lemma center_derived (K : Subgroup G) (h : series G 1 ≤ centralizer (K : Set G)) :
    ⁅K, K⁆ ≤ center G := by
  have u : ⁅⁅K, (⊤ : Subgroup G)⁆, K⁆ = ⊥ :=
    commutator_eq_bot_iff_le_centralizer.mpr ((commutator_mono_left le_top).trans h)
  have v := commutator_commutator_eq_bot_of_rotate u (by rwa [commutator_comm ⊤ K])
  simpa only [coe_top, centralizer_univ] using commutator_eq_bot_iff_le_centralizer.mp v

/- The last nontrivial term lies in every nontrivial invariant normal subgroup. -/
def Monolithic (a : MulAut G) (r : ℕ) : Prop :=
  ∀ N : Subgroup G, N.Normal → Stable a N → N ≠ ⊥ → series G r ≤ N

def CenterFreeStep (q r n b : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ q → ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
    ∀ a : MulAut G, a ^ q = 1 → Nat.card {x : G // a x = x} ≤ n →
    series G (r + 1) = ⊥ → series G r ≠ ⊥ →
    (∀ x : G, a x = x → x ∈ series G 1) → Monolithic a r →
    (∀ x ∈ center G, a x = x → x = 1) → Drop a r b

def PrimeTest (q p r n b : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
    ∀ a : MulAut G, a ^ q = 1 → Nat.card {x : G // a x = x} ≤ n →
    series G (r + 1) = ⊥ → series G r ≠ ⊥ →
    (∀ x : G, a x = x → x ∈ series G 1) → Monolithic a r →
    (∀ x ∈ center G, a x = x → x = 1) →
    (q = 3 → ¬ MonoidHom.FixedPointFree a) → Drop a r b

namespace Graded

noncomputable section

omit [Finite G]

lemma rot {A B C K : Subgroup G} [K.Normal] (h : ⁅⁅B, C⁆, A⁆ ≤ K) (h' : ⁅⁅C, A⁆, B⁆ ≤ K) :
    ⁅⁅A,B⁆,C⁆ ≤ K := by
  have eq (U : Subgroup G) : U ≤ K ↔ U.map (mk' K) = ⊥ := by
    rw [Subgroup.map_eq_bot_iff,ker_mk']
  rw [eq,map_commutator,map_commutator] at h h' ⊢
  exact commutator_commutator_eq_bot_of_rotate h h'

lemma degree_le (i j : ℕ) : ⁅series G i,series G j⁆ ≤ series G (i+j+1) := by
  induction j generalizing i with
  | zero => exact le_rfl
  | succ j ih =>
    rw [commutator_comm]
    change ⁅⁅series G j,⊤⁆,series G i⁆ ≤ _
    apply rot
    · rw [commutator_comm ⊤]
      rw [show i+(j+1)+1 = (i+1)+j+1 by omega]
      exact ih (i+1)
    · exact commutator_mono_left (ih i)

lemma bracket_mem {x y : G} {i j : ℕ} (hx : x ∈ series G i) (hy : y ∈ series G j) :
    ⁅x,y⁆ ∈ series G (i+j+1) := degree_le i j (commutator_mem_commutator hx hy)

abbrev LayerGroup (G : Type) [Group G] (i : ℕ) := series (G ⧸ series G (i+1)) i

lemma layer_central (i : ℕ) : LayerGroup G i ≤ center (G ⧸ series G (i+1)) := by
  simpa only [coe_top,centralizer_univ] using commutator_eq_bot_iff_le_centralizer.mp
    (show ⁅LayerGroup G i,⊤⁆ = ⊥ from series_quot_bot _)

instance layerComm (G : Type) [Group G] (i : ℕ) : CommGroup (LayerGroup G i) :=
  { (inferInstance : Group (LayerGroup G i)) with
    mul_comm := fun _ y => Subtype.ext (mem_center_iff.mp (layer_central i y.property) _) }

abbrev A (G : Type) [Group G] (i : ℕ) := Additive (LayerGroup G i)
abbrev R (G : Type) [Group G] := ∀ i : ℕ, A G i

variable {i j k : ℕ} {x y z : G}

def piece (i : ℕ) (x : G) (hx : x ∈ series G i) : A G i :=
  Additive.ofMul ⟨mk' (series G (i+1)) x, by
    rw [LayerGroup,← series_map (mk' (series G (i+1))) mk_surjective]
    exact mem_map.mpr ⟨x,hx,rfl⟩⟩

def atom (i : ℕ) (x : G) (hx : x ∈ series G i) : R G := Pi.single i (piece i x hx)

lemma exists_piece (u : A G i) : ∃ x, ∃ h : x ∈ series G i, piece i x h = u := by
  have hu : u.toMul.val ∈ series (G ⧸ series G (i+1)) i := u.toMul.property
  rw [← series_map (mk' (series G (i+1))) mk_surjective] at hu
  obtain ⟨x,hx,he⟩ := hu
  exact ⟨x,hx,congrArg Additive.ofMul (Subtype.ext he)⟩

lemma atom_eq (hx : x ∈ series G i) (hy : y ∈ series G i) :
    atom i x hx = atom i y hy ↔ x / y ∈ series G (i+1) := by
  rw [atom,atom,Pi.single_inj,← QuotientGroup.eq_iff_div_mem]
  exact ⟨fun h => congrArg (fun u : A G i => u.toMul.val) h,
    fun h => congrArg Additive.ofMul (Subtype.ext h)⟩

lemma atom_one (i : ℕ) : atom i (1 : G) (one_mem _) = 0 := by
  have he : piece i (1 : G) (one_mem _) = 0 := rfl
  rw [atom,he,Pi.single_zero]

lemma atom_zero (hx : x ∈ series G i) : atom i x hx = 0 ↔ x ∈ series G (i+1) := by
  rw [← atom_one (G := G) i,atom_eq,div_one]

lemma atom_mul (hx : x ∈ series G i) (hy : y ∈ series G i) :
    atom i (x*y) (mul_mem hx hy) = atom i x hx + atom i y hy := by
  rw [atom,atom,atom,← Pi.single_add]
  rfl

lemma atom_inv (hx : x ∈ series G i) : atom i x⁻¹ (inv_mem hx) = -atom i x hx := by
  rw [atom,atom,← Pi.single_neg]
  rfl

lemma atom_conj (hx : x ∈ series G i) (z : G) (h : z * x * z⁻¹ ∈ series G i) :
    atom i (z*x*z⁻¹) h = atom i x hx := by
  rw [atom_eq,div_eq_mul_inv,← commutatorElement_def,← commutatorElement_inv]
  exact inv_mem (commutator_mem_commutator hx (mem_top _))

lemma atom_br_left (hx : x ∈ series G i) (hy : y ∈ series G i) (hz : z ∈ series G j) :
    atom _ ⁅x*y,z⁆ (bracket_mem (mul_mem hx hy) hz) =
      atom _ ⁅x,z⁆ (bracket_mem hx hz) + atom _ ⁅y,z⁆ (bracket_mem hy hz) := by
  have h := (inferInstance : (series G (i+j+1)).Normal).conj_mem _ (bracket_mem hy hz) x
  rw [add_comm (atom _ ⁅x,z⁆ (bracket_mem hx hz)),← atom_conj (bracket_mem hy hz) x h,
    ← atom_mul,atom_eq,
    commutatorElement_mul_left_eq_conj_mul,div_self']
  exact one_mem _

lemma atom_br_right (hx : x ∈ series G i) (hy : y ∈ series G j) (hz : z ∈ series G j) :
    atom _ ⁅x,y*z⁆ (bracket_mem hx (mul_mem hy hz)) =
      atom _ ⁅x,y⁆ (bracket_mem hx hy) + atom _ ⁅x,z⁆ (bracket_mem hx hz) := by
  have h := (inferInstance : (series G (i+j+1)).Normal).conj_mem _ (bracket_mem hx hz) y
  rw [← atom_conj (bracket_mem hx hz) y h,← atom_mul,atom_eq,
    commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅x,y⁆ y, mul_assoc ⁅x,y⁆,div_self']
  exact one_mem _

lemma atom_transport {s t : ℕ} (h : s = t) (h₁ : x ∈ series G s) (h₂ : x ∈ series G t) :
    atom _ x h₁ = atom _ x h₂ := by subst t; rfl

lemma atom_br_swap (hx : x ∈ series G i) (hy : y ∈ series G j) :
    atom _ ⁅x,y⁆ (bracket_mem hx hy) = -atom _ ⁅y,x⁆ (bracket_mem hy hx) := by
  rw [← atom_inv]
  have h : ⁅y,x⁆⁻¹ = ⁅x,y⁆ := commutatorElement_inv _ _
  generalize_proofs h1 h2
  exact (by generalize ⁅y,x⁆⁻¹ = v at h h2 ⊢; subst v; exact atom_transport (by omega) _ _)

lemma atom_br_congr_left {u : G} (hx : x ∈ series G i) (hu : u ∈ series G i)
    (hy : y ∈ series G j) (he : piece i x hx = piece i u hu) :
    atom _ ⁅x,y⁆ (bracket_mem hx hy) = atom _ ⁅u,y⁆ (bracket_mem hu hy) := by
  have hxu := (atom_eq hx hu).mp (congrArg (Pi.single i (M := A G)) he)
  have hh : ⁅x/u,y⁆ ∈ series G (i+j+1+1) := by
    rw [show i+j+1+1 = i+1+j+1 by omega]
    exact bracket_mem hxu hy
  have h := atom_br_left (div_mem hx hu) hu hy
  rw [(atom_zero _).mpr hh,zero_add] at h
  refine Eq.trans ?_ h
  rw [atom_eq,div_mul_cancel,div_self']
  exact one_mem _

lemma atom_br_congr {u v : G} (hx : x ∈ series G i) (hu : u ∈ series G i)
    (hy : y ∈ series G j) (hv : v ∈ series G j)
    (he : piece i x hx = piece i u hu) (hf : piece j y hy = piece j v hv) :
    atom _ ⁅x,y⁆ (bracket_mem hx hy) = atom _ ⁅u,v⁆ (bracket_mem hu hv) := by
  rw [atom_br_congr_left hx hu hy he,atom_br_swap hu hy,atom_br_swap hu hv,
    atom_br_congr_left hy hv hu hf]

def rep (u : A G i) : G := (exists_piece u).choose
lemma rep_mem (u : A G i) : rep u ∈ series G i := (exists_piece u).choose_spec.choose
lemma rep_spec (u : A G i) : piece i (rep u) (rep_mem u) = u :=
  (exists_piece u).choose_spec.choose_spec

def pair (u : A G i) (v : A G j) : R G := atom _ _ (bracket_mem (rep_mem u) (rep_mem v))

lemma pair_piece (hx : x ∈ series G i) (hy : y ∈ series G j) :
    pair (piece i x hx) (piece j y hy) = atom _ _ (bracket_mem hx hy) :=
  atom_br_congr _ _ _ _ (rep_spec _) (rep_spec _)

lemma pair_add (u v : A G i) (w : A G j) : pair (u+v) w = pair u w + pair v w := by
  obtain ⟨a,ha,rfl⟩ := exists_piece u
  obtain ⟨b,hb,rfl⟩ := exists_piece v
  obtain ⟨c,hc,rfl⟩ := exists_piece w
  change pair (piece i (a*b) (mul_mem ha hb)) _ = _
  rw [pair_piece,pair_piece,pair_piece,atom_br_left ha hb hc]

lemma pair_add' (u : A G i) (v w : A G j) : pair u (v+w) = pair u v + pair u w := by
  obtain ⟨a,ha,rfl⟩ := exists_piece u
  obtain ⟨b,hb,rfl⟩ := exists_piece v
  obtain ⟨c,hc,rfl⟩ := exists_piece w
  change pair _ (piece j (b*c) (mul_mem hb hc)) = _
  rw [pair_piece,pair_piece,pair_piece,atom_br_right ha hb hc]

@[simp] lemma pair_zero (u : A G i) (j : ℕ) : pair u (0 : A G j) = 0 := by
  simpa using (pair_add' u (0 : A G j) 0).symm
@[simp] lemma zero_pair (i : ℕ) (v : A G j) : pair (0 : A G i) v = 0 := by
  simpa using (pair_add (0 : A G i) 0 v).symm

def bracket (r : ℕ) (u v : R G) : R G :=
  ∑ i ∈ Finset.range (r+1), ∑ j ∈ Finset.range (r+1), pair (u i) (v j)

lemma bracket_add (r : ℕ) (u v w : R G) : bracket r (u+v) w = bracket r u w + bracket r v w := by
  simp only [bracket,Pi.add_apply,pair_add,Finset.sum_add_distrib]
lemma bracket_add' (r : ℕ) (u v w : R G) : bracket r u (v+w) = bracket r u v + bracket r u w := by
  simp only [bracket,Pi.add_apply,pair_add',Finset.sum_add_distrib]

lemma piece_high {r : ℕ} (hc : series G (r + 1) = ⊥) (hi : r < i) (v : A G i) : v = 0 := by
  obtain ⟨x,hx,rfl⟩ := exists_piece v
  have he := (⊤ : Subgroup G).lowerCentralSeries_antitone (show r+1 ≤ i from hi) hx
  have hx' : x = 1 := mem_bot.mp (hc ▸ (show x ∈ series G (r+1) from he))
  subst x; rfl

lemma bracket_atom {r : ℕ} (hc : series G (r + 1) = ⊥)
    (hx : x ∈ series G i) (hy : y ∈ series G j) :
    bracket r (atom i x hx) (atom j y hy) = atom _ _ (bracket_mem hx hy) := by
  rw [← pair_piece,bracket,Finset.sum_eq_single i]
  · rw [atom,Pi.single_eq_same,Finset.sum_eq_single j]
    · rw [atom,Pi.single_eq_same]
    · intro k _ hne
      rw [atom,Pi.single_eq_of_ne hne,pair_zero]
    · intro h
      rw [piece_high hc (Nat.not_lt.mp (mt Finset.mem_range.mpr h)) (atom j y hy j),pair_zero]
  · intro k _ hne
    simp only [atom,Pi.single_eq_of_ne hne,zero_pair,Finset.sum_const_zero]
  · intro h
    rw [piece_high hc (Nat.not_lt.mp (mt Finset.mem_range.mpr h)) (atom i x hx i)]
    simp

lemma decompose {r : ℕ} (hc : series G (r + 1) = ⊥) (u : R G) :
    u = ∑ i ∈ Finset.range (r+1), atom i (rep (u i)) (rep_mem (u i)) := by
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · rw [atom,Pi.single_eq_same,rep_spec]
  · intro j _ hji
    rw [atom,Pi.single_eq_of_ne hji.symm]
  · intro h
    exact piece_high hc (Nat.not_lt.mp (mt Finset.mem_range.mpr h)) _

theorem induction {r : ℕ} (hc : series G (r + 1) = ⊥) {P : R G → Prop}
    (base : ∀ i x (hx : x ∈ series G i), P (atom i x hx))
    (add : ∀ u v, P u → P v → P (u + v)) (u : R G) : P u := by
  rw [decompose hc u]
  have hz : P 0 := by rw [← atom_one 0]; exact base _ _ _
  exact Finset.sum_induction _ _ add hz (fun _ _ => base _ _ _)

lemma bracket_skew {r : ℕ} (hc : series G (r + 1) = ⊥) (u v : R G) :
    bracket r u v = -bracket r v u := by
  induction u using induction hc with
  | base i x hx =>
    induction v using induction hc with
    | base j y hy =>
      rw [bracket_atom hc hx hy,bracket_atom hc hy hx,atom_br_swap hx hy]
    | add a b ha hb => rw [bracket_add',bracket_add,ha,hb,neg_add]
  | add a b ha hb => rw [bracket_add,bracket_add',ha,hb,neg_add]

lemma bracket_zero (r : ℕ) (v : R G) : bracket r 0 v = 0 := by
  simp [bracket]

lemma bracket_neg (r : ℕ) (u v : R G) : bracket r (-u) v = -bracket r u v := by
  exact neg_eq_of_add_eq_zero_right (by rw [← bracket_add,add_neg_cancel,bracket_zero]) |>.symm

lemma conj_term {r s : ℕ} (hc : series G (r + 1) = ⊥) (hx : x ∈ series G i)
    (hy : y ∈ series G j) (hz : z ∈ series G k) (he : s = i + j + 1 + k + 1) :
    ∃ ht : x * ⁅⁅x⁻¹,y⁆,z⁆ * x⁻¹ ∈ series G s,
      atom s _ ht = - bracket r (bracket r (atom _ _ hx) (atom _ _ hy)) (atom _ _ hz) := by
  subst s
  have h := bracket_mem (bracket_mem (inv_mem hx) hy) hz
  refine ⟨(inferInstance : (series G (i+j+1+k+1)).Normal).conj_mem _ h x, ?_⟩
  rw [atom_conj h,← bracket_atom hc (bracket_mem (inv_mem hx) hy) hz,
    ← bracket_atom hc (inv_mem hx) hy,atom_inv,bracket_neg,bracket_neg]

lemma jacobi_atoms {r : ℕ} (hc : series G (r + 1) = ⊥) (hx : x ∈ series G i)
    (hy : y ∈ series G j) (hz : z ∈ series G k) :
    bracket r (bracket r (atom _ _ hx) (atom _ _ hy)) (atom _ _ hz) +
    bracket r (bracket r (atom _ _ hz) (atom _ _ hx)) (atom _ _ hy) +
    bracket r (bracket r (atom _ _ hy) (atom _ _ hz)) (atom _ _ hx) = 0 := by
  obtain ⟨h₁,e₁⟩ := conj_term hc hx hy hz rfl
  obtain ⟨h₂,e₂⟩ := conj_term hc hz hx hy (show i+j+1+k+1 = k+i+1+j+1 by omega)
  obtain ⟨h₃,e₃⟩ := conj_term hc hy hz hx (show i+j+1+k+1 = j+k+1+i+1 by omega)
  have he := conj_commutatorElement_left_commutatorElement_mul x y z
  rw [mul_assoc _ z, mul_assoc _ (_ * _) z⁻¹, mul_assoc _ y, mul_assoc _ (_ * _) y⁻¹] at he
  apply neg_eq_zero.mp
  rw [neg_add,neg_add,← e₁,← e₂,← e₃,← atom_mul,← atom_mul,atom_zero,he]
  exact one_mem _

lemma jacobi {r : ℕ} (hc : series G (r + 1) = ⊥) (u v w : R G) :
    bracket r (bracket r u v) w + bracket r (bracket r w u) v +
      bracket r (bracket r v w) u = 0 := by
  induction u using induction hc with
  | base i x hx =>
    induction v using induction hc with
    | base j y hy =>
      induction w using induction hc with
      | base k z hz => exact jacobi_atoms hc hx hy hz
      | add a b ha hb =>
        simp only [bracket_add,bracket_add']
        exact (by convert congrArg₂ (· + ·) ha hb using 1 <;> abel)
    | add a b ha hb =>
      simp only [bracket_add,bracket_add']
      exact (by convert congrArg₂ (· + ·) ha hb using 1 <;> abel)
  | add a b ha hb =>
    simp only [bracket_add,bracket_add']
    exact (by convert congrArg₂ (· + ·) ha hb using 1 <;> abel)

variable {r : ℕ}

/- The automorphism induced on each lower central factor. -/
def onLayer (a : MulAut G) (i : ℕ) : A G i →+ A G i :=
  let e : MulAut (G ⧸ series G (i+1)) := QuotientGroup.congr _ _ a
    (characteristic_iff_map_eq.mp inferInstance a)
  AddMonoidHom.mk' (fun u => Additive.ofMul ⟨e u.toMul.val,stable_series e i _ u.toMul.property⟩)
    (fun _ _ => congrArg Additive.ofMul (Subtype.ext (map_mul e _ _)))

def onR (a : MulAut G) : R G →+ R G :=
  AddMonoidHom.mk' (fun u i => onLayer a i (u i)) (fun _ _ => funext fun _ => map_add _ _ _)

lemma onR_atom (a : MulAut G) (hx : x ∈ series G i) :
    onR a (atom i x hx) = atom i (a x) (stable_series a _ _ hx) := by
  funext j
  change onLayer a j (Pi.single (M := A G) i (piece i x hx) j) = Pi.single (M := A G) i _ j
  by_cases he : j = i
  · subst j; rw [Pi.single_eq_same,Pi.single_eq_same]; rfl
  rw [Pi.single_eq_of_ne he,Pi.single_eq_of_ne he,map_zero]

lemma onR_br (hc : series G (r + 1) = ⊥) (a : MulAut G) (u v : R G) :
    onR a (bracket r u v) = bracket r (onR a u) (onR a v) := by
  induction u using induction hc with
  | base i x hx =>
    induction v using induction hc with
    | base j y hy =>
      rw [bracket_atom hc hx hy, onR_atom, onR_atom, onR_atom,
        bracket_atom hc (stable_series a _ _ hx) (stable_series a _ _ hy), atom_eq,
        map_commutatorElement, div_self']
      exact one_mem _
    | add u v hu hv => rw [bracket_add',map_add,map_add,bracket_add',hu,hv]
  | add u v hu hv => rw [bracket_add,map_add,map_add,bracket_add,hu,hv]

lemma onR_pow (a : MulAut G) (hx : x ∈ series G i) (l : ℕ) :
    ((onR a) : R G → R G)^[l] (atom i x hx) = atom i ((a^l) x) (stable_series (a^l) _ _ hx) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply',ih,onR_atom,pow_succ']; rfl

lemma onR_period (hc : series G (r + 1) = ⊥) (a : MulAut G) (ha : a ^ q = 1) :
    (⇑(onR a))^[q] = id := by
  funext u
  induction u using induction hc with
  | base i x hx => rw [onR_pow,id_eq,atom_eq,ha]; simp
  | add x y hx hy =>
    change (⇑(onR a))^[q] (x+y) = x+y
    rw [iterate_map_add,hx,hy]; rfl

variable [Fact q.Prime]

abbrev E (q : ℕ) (G : Type) [Group G] := ZMod q → R G

def conv (r : ℕ) (u v : E q G) : E q G :=
  fun t => ∑ a : ZMod q, bracket r (u a) (v (t-a))

lemma conv_add (u v w : E q G) : conv r (u+v) w = conv r u w + conv r v w := by
  funext t; simp only [conv,Pi.add_apply,bracket_add,Finset.sum_add_distrib]
lemma conv_add' (u v w : E q G) : conv r u (v+w) = conv r u v + conv r u w := by
  funext t; simp only [conv,Pi.add_apply,bracket_add',Finset.sum_add_distrib]

lemma conv_pulse (a b : ZMod q) (u v : R G) :
    conv r (Pi.single a u) (Pi.single b v) = Pi.single (a+b) (bracket r u v) := by
  funext t
  rw [conv,Finset.sum_eq_single a]
  · rw [Pi.single_eq_same,Pi.single_apply,Pi.single_apply]
    by_cases he : t = a+b
    · subst t; simp
    · have he' : t-a ≠ b := fun h => he (by rw [sub_eq_iff_eq_add.mp h,add_comm])
      simp [he',he,bracket]
  · intro c _ hn; rw [Pi.single_eq_of_ne hn,bracket_zero]
  · simp

lemma pulse_induction {P : E q G → Prop} (base : ∀ a u, P (Pi.single a u))
    (add : ∀ u v, P u → P v → P (u + v)) (u : E q G) : P u := by
  have hs : u = ∑ i : ZMod q, Pi.single i (u i) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i, Pi.single_eq_same]
    · intro j _ h; rw [Pi.single_eq_of_ne h.symm]
    · simp
  have hz : P 0 := by simpa only [Pi.single_zero] using base 0 0
  rw [hs]
  exact Finset.sum_induction _ _ add hz (fun i _ => base _ _)

lemma conv_skew (hc : series G (r + 1) = ⊥) (u v : E q G) : conv r u v = -conv r v u := by
  induction u using pulse_induction with
  | base i x =>
    induction v using pulse_induction with
    | base j y =>
      rw [conv_pulse,conv_pulse,add_comm i j,bracket_skew hc x y,Pi.single_neg]
    | add a b ha hb => rw [conv_add',conv_add,ha,hb,neg_add]
  | add a b ha hb => rw [conv_add,conv_add',ha,hb,neg_add]

lemma conv_jacobi (hc : series G (r + 1) = ⊥) (u v w : E q G) :
    conv r (conv r u v) w + conv r (conv r w u) v + conv r (conv r v w) u = 0 := by
  induction u using pulse_induction with
  | base i x =>
    induction v using pulse_induction with
    | base j y =>
      induction w using pulse_induction with
      | base k z =>
        simp only [conv_pulse]
        rw [show k+i+j = i+j+k by abel,show j+k+i = i+j+k by abel,← Pi.single_add,
          ← Pi.single_add,jacobi hc,Pi.single_zero]
      | add a b ha hb =>
        simp only [conv_add,conv_add']
        exact (by convert congrArg₂ (· + ·) ha hb using 1 <;> abel)
    | add a b ha hb =>
      simp only [conv_add,conv_add']
      exact (by convert congrArg₂ (· + ·) ha hb using 1 <;> abel)
  | add a b ha hb =>
    simp only [conv_add,conv_add']
    exact (by convert congrArg₂ (· + ·) ha hb using 1 <;> abel)

/- The sum-zero representation discards the trivial cyclotomic component. -/
def Pure (a : MulAut G) (d : ZMod q) (u : E q G) : Prop :=
  (∑ t, u t) = 0 ∧ ∀ t, onR a (u t) = u (t+d)

lemma pure_conv (hc : series G (r + 1) = ⊥) {a : MulAut G} {d e : ZMod q} {u v : E q G}
    (hu : Pure a d u) (hv : Pure a e v) : Pure a (d+e) (conv r u v) := by
  constructor
  · simp only [conv]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    let f : R G →+ R G := AddMonoidHom.mk' (bracket r (u s)) (bracket_add' (r := r) (u s))
    change ∑ t, f (v (t-s)) = 0
    rw [← map_sum,show (∑ t, v (t-s)) = ∑ t, v t from Equiv.sum_comp (Equiv.subRight s) v,
        hv.1,map_zero]
  · intro t
    rw [conv,conv,map_sum]
    apply Fintype.sum_equiv (Equiv.addRight d)
    intro i
    rw [onR_br hc,hu.2,hv.2]
    change bracket r (u (i+d)) _ = bracket r (u (i+d)) (v (t+(d+e)-(i+d)))
    rw [show t+(d+e)-(i+d) = t-i+e by abel]

open PrimeWords

abbrev B (a : MulAut G) (q : ℕ) [Fact q.Prime] :=
  {s : ZMod q × E q G // Pure a s.1 s.2}

variable {a : MulAut G}

def deg (u : B a q) := u.val.1
def vec (u : B a q) := u.val.2
def live (u : B a q) := vec u ≠ 0

def op (hc : series G (r + 1) = ⊥) (x y : B a q) : B a q :=
  ⟨(deg x + deg y, conv r (vec x) (vec y)),pure_conv hc x.property y.property⟩

@[simp] lemma vec_op (hc : series G (r + 1) = ⊥) (x y : B a q) :
    vec (op hc x y) = conv r (vec x) (vec y) := rfl

@[simp] lemma deg_op (hc : series G (r + 1) = ⊥) (x y : B a q) :
    deg (op hc x y) = deg x + deg y := rfl

def right (r : ℕ) (v : E q G) : E q G →+ E q G :=
  AddMonoidHom.mk' (fun u => conv r u v) (fun _ _ => conv_add _ _ _)
def left (r : ℕ) (u : E q G) : E q G →+ E q G :=
  AddMonoidHom.mk' (conv r u) (fun _ _ => conv_add' _ _ _)

def post (r : ℕ) : List (B a q) → E q G →+ E q G
  | [] => AddMonoidHom.id _
  | x :: w => (post r w).comp (right r (vec x))

lemma vec_act (hc : series G (r + 1) = ⊥) (x : B a q) (w : List (B a q)) :
    vec (act (op hc) x w) = post r w (vec x) := by
  induction w generalizing x with
  | nil => rfl
  | cons v w ih => rw [act_cons,ih,vec_op]; rfl

lemma conv_neg (x y : E q G) : conv r (-x) y = -conv r x y := map_neg (right r y) x

lemma triple_diff (hc : series G (r + 1) = ⊥) (u v w : E q G) :
    conv r u (conv r v w) = conv r (conv r u v) w - conv r (conv r u w) v := by
  have hh := conv_jacobi hc u v w
  rw [conv_skew hc w u,conv_neg,conv_skew hc (conv r v w) u,← sub_eq_add_neg,← sub_eq_add_neg] at hh
  exact (sub_eq_zero.mp hh).symm

theorem calculus (hc : series G (r + 1) = ⊥) :
    Calculus (deg (a := a) (q := q)) (op hc) live := by
  refine ⟨fun _ _ => rfl,?_,?_,?_⟩
  · intro x y h he
    apply h
    rw [vec_op, show vec x = 0 from he]
    exact map_zero (right r _)
  · intro x y w h he
    apply h
    rw [vec_act,vec_op,conv_skew hc,map_neg]
    rw [vec_act,vec_op] at he
    rw [he,neg_zero]
  · intro x
    constructor
    · intro l w y z h
      by_contra! he
      obtain ⟨hy,hz⟩ := he
      unfold live at hy hz
      rw [not_ne_iff] at hy hz
      simp only [act_append,act_cons,act_nil,vec_act hc _ w,vec_op] at hy hz
      rw [triple_diff hc,map_sub,hy,sub_zero] at hz
      apply h
      simpa only [act_append,act_cons,act_nil,vec_act hc _ w,vec_op] using hz
    · intro l w y z h
      by_contra! he
      obtain ⟨hy,hz⟩ := he
      unfold live at hy hz
      rw [not_ne_iff] at hy hz
      simp only [act_append,act_cons,act_nil,vec_act hc _ w,vec_op] at hy hz
      apply h
      simp only [act_append,act_cons,act_nil,vec_act hc _ w,vec_op]
      rw [triple_diff hc,map_sub,hy,hz,sub_zero]

/- Low coordinates vanish on iterated products. -/
lemma deep_bracket (u v : R G) (hu : ∀ l < i, u l = 0) (k : ℕ) (hk : k < i + 1) :
    bracket r u v k = 0 := by
  rw [bracket, Finset.sum_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hl : l < i
  · rw [hu l hl,zero_pair]; rfl
  exact Pi.single_eq_of_ne (by omega : k ≠ l+j+1) _

lemma deep_post (x : E q G) (w : List (B a q)) (hi : ∀ t k, k < i → x t k = 0) :
    ∀ t k, k < i+w.length → post r w x t k = 0 := by
  induction w generalizing i x with
  | nil => exact hi
  | cons y w ih =>
    intro t k hk
    apply ih (conv r x (vec y)) (i := i+1) _ t k
    · rw [List.length_cons] at hk; omega
    · intro t' k' hk'
      rw [conv,Finset.sum_apply]
      exact Finset.sum_eq_zero fun s _ => deep_bracket _ _ (hi s) _ hk'

lemma bounded_length (hc : series G (r + 1) = ⊥) (x : B a q) (w : List (B a q))
    (h : live (act (op hc) x w)) : w.length ≤ r := by
  by_contra! he
  apply h
  rw [vec_act]
  funext t k
  by_cases hk : r < k
  · exact piece_high hc hk _
  exact deep_post (vec x) w (i := 0) (by simp) t k (by omega)

def turn (a : MulAut G) (t : ZMod q) : R G →+ R G :=
  AddMonoidHom.mk' (⇑(onR a))^[t.val] (iterate_map_add _ _)

lemma turn_next (hc : series G (r + 1) = ⊥) (ha : a ^ q = 1) (t : ZMod q) (x : R G) :
    onR a (turn a t x) = turn a (t+1) x := by
  have hp : Function.IsPeriodicPt (⇑(onR a)) q x := congrFun (onR_period hc a ha) x
  let : Fact (1 < q) := ⟨(Fact.out : q.Prime).one_lt⟩
  change onR a ((⇑(onR a))^[t.val] x) = (⇑(onR a))^[(t+1).val] x
  rw [ZMod.val_add,ZMod.val_one,hp.iterate_mod_apply,Function.iterate_succ_apply']

/- The cyclic Fourier transformation with coefficients in the integral group ring. -/
def proj (a : MulAut G) (d : ZMod q) : E q G →+ E q G :=
  AddMonoidHom.mk' (fun u s => ∑ t : ZMod q, turn a t (u (s - t*d)))
    (fun u v => by funext s; simp only [Pi.add_apply,map_add,Finset.sum_add_distrib])

lemma proj_apply (u : E q G) (d s : ZMod q) :
    proj a d u s = ∑ t, turn a t (u (s-t*d)) := rfl

lemma pure_proj (hc : series G (r + 1) = ⊥) (ha : a ^ q = 1) {u : E q G}
    (hu : ∑ s, u s = 0) (d : ZMod q) : Pure a d (proj a d u) := by
  constructor
  · simp only [proj_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [← map_sum,show (∑ s, u (s-t*d)) = ∑ s, u s from Equiv.sum_comp (Equiv.subRight _) u,
      hu,map_zero]
  · intro s
    rw [proj_apply,map_sum,proj_apply]
    apply Fintype.sum_equiv (Equiv.addRight 1)
    intro t
    rw [turn_next hc ha]
    change turn a (t+1) _ = turn a (t+1) (u (s+d-(t+1)*d))
    rw [add_mul,one_mul,show s+d-(t*d+d) = s-t*d by abel]

lemma sum_proj (a : MulAut G) {u : E q G} (hu : ∑ s, u s = 0) :
    ∑ d : ZMod q, proj a d u = q • u := by
  funext s
  rw [Finset.sum_apply,Pi.smul_apply]
  simp only [proj_apply]
  rw [Finset.sum_comm,Finset.sum_eq_single 0]
  · simp only [zero_mul,sub_zero,Finset.sum_const,Finset.card_univ,ZMod.card]
    have ht (x : R G) : turn a (0 : ZMod q) x = x := by
      change (⇑(onR a))^[ZMod.val (0 : ZMod q)] x = x
      rw [ZMod.val_zero]; rfl
    rw [ht]
  · intro t _ ht
    rw [← map_sum]
    have he : (∑ d, u (s-t*d)) = ∑ s, u s := by
      apply Fintype.sum_equiv ((Equiv.mulLeft₀ t ht).trans (Equiv.subLeft s))
      intro d; rfl
    rw [he,hu,map_zero]
  · simp

lemma pure_turn {d : ZMod q} {u : E q G} (hu : Pure a d u) (s t : ZMod q) :
    turn a t (u s) = u (s+t*d) := by
  have h (n : ℕ) : (⇑(onR a))^[n] (u s) = u (s+(n : ZMod q)*d) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',ih,hu.2,Nat.cast_succ,add_mul,one_mul,add_assoc]
  change (⇑(onR a))^[t.val] (u s) = _
  simpa only [ZMod.natCast_zmod_val] using h t.val

lemma proj_of_pure {d : ZMod q} {u : E q G} (hu : Pure a d u) (e : ZMod q) :
    proj a e u = if e = d then q • u else 0 := by
  funext s
  rw [proj_apply]
  simp only [pure_turn hu]
  split_ifs with h
  · subst e; simp [ZMod.card]
  · change _ = 0
    rw [← hu.1]
    apply Fintype.sum_equiv ((Equiv.mulRight₀ (d-e) (sub_ne_zero.mpr (Ne.symm h))).trans
      (Equiv.addLeft s))
    intro t
    change u _ = u (s+t*(d-e))
    rw [mul_sub,show s+(t*d-t*e) = s-t*e+t*d by abel]

def pulse (t : ZMod q) : R G →+ E q G :=
  AddMonoidHom.mk' (fun x => Pi.single t x) (fun _ _ => Pi.single_add t _ _)

def ray (t : ZMod q) : R G →+ E q G :=
  AddMonoidHom.mk' (fun x => q • pulse t x - fun _ => x) (by
    intro x y
    rw [map_add,smul_add]
    funext s
    simp only [Pi.add_apply,Pi.sub_apply]; abel)

omit [Fact q.Prime] in
lemma ray_apply (t s : ZMod q) (x : R G) :
    ray t x s = (if s = t then q • x else 0) - x := by
  change (q • (Pi.single t x : E q G)) s - x = _
  rw [Pi.smul_apply,Pi.single_apply]; split <;> simp

lemma ray_sum (t : ZMod q) (x : R G) : ∑ s, ray t x s = 0 := by
  simp only [ray_apply,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,ZMod.card,sub_self]

lemma ray_sum_vec (u : E q G) (hu : ∑ s, u s = 0) : ∑ t, ray t (u t) = q • u := by
  funext s
  simp only [Finset.sum_apply,ray_apply,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,hu,sub_zero,Pi.smul_apply]

lemma conv_ray (t s : ZMod q) (u v : R G) :
    conv r (ray t u) (ray s v) = q • ray (t+s) (bracket r u v) := by
  funext k
  rw [conv]
  have h (j : ZMod q) : bracket r (ray t u j) (ray s v (k-j)) =
      (if j = t then q • bracket r u (ray s v (k-j)) else 0) - bracket r u (ray s v (k-j)) := by
    rw [ray_apply]
    let f : R G →+ R G := AddMonoidHom.mk' (fun x => bracket r x (ray s v (k-j)))
      (fun _ _ => bracket_add _ _ _ _)
    change f _ = _
    rw [map_sub]; split_ifs <;> simp only [map_nsmul,map_zero] <;> rfl
  simp only [h,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  let f : R G →+ R G := AddMonoidHom.mk' (bracket r u) (bracket_add' r u)
  have hz : (∑ j, f (ray s v (k-j))) = 0 := by
    rw [← map_sum,show (∑ j, ray s v (k-j)) = ∑ j, ray s v j from
      Equiv.sum_comp (Equiv.subLeft _) _,ray_sum,map_zero]
  change q • f (ray s v (k-t)) - (∑ j, f (ray s v (k-j))) = _
  rw [hz,sub_zero,Pi.smul_apply,ray_apply,ray_apply,map_sub]
  simp only [show k-t = s ↔ k = t+s by rw [sub_eq_iff_eq_add,add_comm]]
  split_ifs <;> simp only [map_nsmul,map_zero] <;> rfl

omit [Fact q.Prime] in
lemma cancel_q (hpq : p.Coprime q) (hG : IsPGroup p G) {u : E q G} (he : q • u = 0) :
    u = 0 := by
  funext t i
  have h := congrFun (congrFun he t) i
  change q • u t i = 0 at h
  have hL := (hG.to_quotient (series G (i+1))).to_subgroup (LayerGroup G i)
  apply Additive.toMul.injective
  apply (hL.powEquiv hpq).injective
  rw [IsPGroup.powEquiv_apply,IsPGroup.powEquiv_apply]
  change (u t i).toMul ^ q = (1 : LayerGroup G i) ^ q
  rw [one_pow]
  exact congrArg Additive.toMul h

def mode (hc : series G (r + 1) = ⊥) (ha : a ^ q = 1) (d t : ZMod q)
    (x : G) (hx : x ∈ series G i) : B a q :=
  ⟨(d, proj a d (ray t (atom _ x hx))),pure_proj hc ha (ray_sum _ _) _⟩

lemma mode_def (hc : series G (r + 1) = ⊥) (ha : a ^ q = 1) (d t : ZMod q) (hx : x ∈ series G i) :
    vec (mode hc ha d t x hx) = proj a d (ray t (atom _ x hx)) := rfl

lemma sum_mode (hc : series G (r + 1) = ⊥) (ha : a ^ q = 1) (t : ZMod q) (hx : x ∈ series G i) :
    ∑ d, vec (mode hc ha d t x hx) = q • ray t (atom _ x hx) := sum_proj a (ray_sum _ _)

lemma split_mode (hc : series G (r + 1) = ⊥) (ha : a ^ q = 1) (hpq : p.Coprime q)
    (hG : IsPGroup p G) (d t s : ZMod q) (hx : x ∈ series G i) (hy : y ∈ series G j)
    (f : E q G →+ E q G)
    (hn : f (vec (mode hc ha d (t + s) _ (bracket_mem hx hy))) ≠ 0) :
    ∃ l k : ZMod q, d = l+k ∧
      f (conv r (vec (mode hc ha l t _ hx)) (vec (mode hc ha k s _ hy))) ≠ 0 := by
  by_contra! h
  let u (l : ZMod q) := mode hc ha l t _ hx
  let v (k : ZMod q) := mode hc ha k s _ hy
  let F := f.comp (proj a d)
  have ht (l k : ZMod q) : F (conv r (vec (u l)) (vec (v k))) = 0 := by
    have hpur : Pure a (l+k) (conv r (vec (u l)) (vec (v k))) :=
      pure_conv hc (u l).property (v k).property
    rw [show F = f.comp (proj a d) from rfl,AddMonoidHom.comp_apply,proj_of_pure hpur]
    change f (if d = l+k then q • conv r (vec (u l)) (vec (v k)) else 0) = 0
    split_ifs with hd
    · rw [map_nsmul,show f (conv r (vec (u l)) (vec (v k))) = 0 from h l k hd,smul_zero]
    exact map_zero _
  have hz : F (conv r (∑ l, vec (u l)) (∑ k, vec (v k))) = 0 := by
    change F (right r (∑ k, vec (v k)) (∑ l, vec (u l))) = 0
    rw [map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro l _
    change F (left r (vec (u l)) (∑ k, vec (v k))) = 0
    rw [map_sum,map_sum]
    exact Finset.sum_eq_zero fun k _ => ht l k
  dsimp only [u,v] at hz
  rw [sum_mode,sum_mode] at hz
  have hsm (v w : E q G) : conv r (q • v) (q • w) = q • (q • conv r v w) := by
    change right r (q • w) (q • v) = _
    rw [map_nsmul]
    exact congrArg (q • ·) (map_nsmul (left r v) q w)
  rw [hsm,conv_ray,bracket_atom hc hx hy,map_nsmul,map_nsmul,map_nsmul] at hz
  exact hn (cancel_q hpq hG (cancel_q hpq hG (cancel_q hpq hG hz)))

omit [Fact q.Prime] in
lemma generated_ne (H : Subgroup G) (f : R G →+ E q G) (hz : z ∈ H.lowerCentralSeries (i + 1))
    (hn : f (atom _ z (lowerCentralSeries_mono (i + 1) (show H ≤ ⊤ from le_top) hz)) ≠ 0) :
    ∃ x, ∃ hx : x ∈ H.lowerCentralSeries i, ∃ y, ∃ _ : y ∈ H,
      f (atom _ _ (bracket_mem (lowerCentralSeries_mono i (show H ≤ ⊤ from le_top) hx)
        (show y ∈ series G 0 from mem_top _))) ≠ 0 := by
  by_contra! hn'
  apply hn
  have hall (u : G) (hu : u ∈ H.lowerCentralSeries (i+1)) :
      f (atom _ u (lowerCentralSeries_mono (i+1) (show H ≤ ⊤ from le_top) hu)) = 0 := by
    change u ∈ closure {v | ∃ x ∈ H.lowerCentralSeries i, ∃ y ∈ H, ⁅x,y⁆ = v} at hu
    induction hu using closure_induction with
    | one => rw [atom_one,map_zero]
    | mem v hv =>
      obtain ⟨x,hx,y,hy,rfl⟩ := hv
      exact hn' x hx y hy
    | mul x y hx hy h1 h2 =>
      have hu : x ∈ series G (i+1) := lowerCentralSeries_mono (i+1) (show H ≤ ⊤ from le_top) hx
      have hv : y ∈ series G (i+1) := lowerCentralSeries_mono (i+1) (show H ≤ ⊤ from le_top) hy
      rw [atom_mul hu hv,map_add,h1,h2,zero_add]
    | inv x hx h =>
      have hu : x ∈ series G (i+1) := lowerCentralSeries_mono (i+1) (show H ≤ ⊤ from le_top) hx
      rw [atom_inv hu,map_neg,h,neg_zero]
  exact hall z hz

lemma mode_step (hc : series G (r + 1) = ⊥) (ha : a ^ q = 1) (hpq : p.Coprime q)
    (hG : IsPGroup p G) (H : Subgroup G) (d t : ZMod q) (hz : z ∈ H.lowerCentralSeries (i + 1))
    (f : E q G →+ E q G)
    (hn : f (vec (mode hc ha d t z (lowerCentralSeries_mono _ (show H ≤ ⊤ from le_top) hz))) ≠ 0) :
    ∃ x, ∃ hx : x ∈ series G i, ∃ y ∈ H, ∃ l k : ZMod q, d = l+k ∧
      f (conv r (vec (mode hc ha l t x hx))
        (vec (mode hc ha k 0 y (show y ∈ series G 0 from mem_top y)))) ≠ 0 := by
  obtain ⟨x,hx,y,hy,hw⟩ := generated_ne (i := i) (z := z) H ((f.comp (proj a d)).comp (ray t)) hz hn
  have hu : x ∈ series G i := lowerCentralSeries_mono i (show H ≤ ⊤ from le_top) hx
  refine ⟨x,hu,y,hy,split_mode hc ha hpq hG d t 0 hu (show y ∈ series G 0 from mem_top y) f ?_⟩
  rw [add_zero t]; exact hw

lemma long_of_mode (hc : series G (r + 1) = ⊥) (ha : a ^ q = 1) (hpq : p.Coprime q)
    (hG : IsPGroup p G) (d t : ZMod q) (hz : z ∈ series G i) (f : E q G →+ E q G)
    (hn : f (vec (mode hc ha d t z hz)) ≠ 0) :
    ∃ x : B a q, ∃ w : List (B a q), w.length = i ∧ f (vec (act (op hc) x w)) ≠ 0 := by
  induction i generalizing z d f with
  | zero => exact ⟨_,[],rfl,hn⟩
  | succ i ih =>
    obtain ⟨x,hx,y,_,l,k,_,h⟩ := mode_step (i := i) (z := z) hc ha hpq hG ⊤ d t hz f hn
    let u := mode hc ha k 0 y (show y ∈ series G 0 from mem_top y)
    obtain ⟨b,w,hw,hb⟩ := ih l hx (f.comp (right r (vec u))) h
    exact ⟨b,w ++ [u],by simp [hw],by rw [act_append]; exact hb⟩

lemma long_product (hc : series G (r + 1) = ⊥) (ha : a ^ q = 1) (hpq : p.Coprime q)
    (hG : IsPGroup p G) (hne : series G r ≠ ⊥) :
    ∃ x : B a q, ∃ w : List (B a q), w.length = r ∧ live (act (op hc) x w) := by
  rw [ne_eq,eq_bot_iff_forall] at hne
  push Not at hne
  obtain ⟨x,hx,hne⟩ := hne
  have hm : ∃ d : ZMod q, vec (mode hc ha d 0 x hx) ≠ 0 := by
    by_contra! h
    have he := cancel_q hpq hG ((sum_mode hc ha 0 hx).symm.trans
      (Finset.sum_eq_zero (fun d _ => h d)))
    have hz := congrFun he (1 : ZMod q)
    rw [ray_apply, ite_eq_right one_ne_zero, zero_sub, Pi.zero_apply, neg_eq_zero,
      atom_zero, hc, mem_bot] at hz
    exact hne hz
  obtain ⟨d,hd⟩ := hm
  exact long_of_mode hc ha hpq hG d 0 hx (AddMonoidHom.id _) hd

lemma fixed_piece [Finite G] (hp : p.Prime) (hpq : p ≠ q) (hG : IsPGroup p G)
    (ha : a ^ q = 1) (u : A G i) (hu : onLayer a i u = u) :
    ∃ x, ∃ hx : x ∈ series G i, a x = x ∧ piece i x hx = u := by
  obtain ⟨v,hv,rfl⟩ := exists_piece u
  let f := mk' (series G (i+1))
  let d : MulAut (G ⧸ series G (i+1)) := QuotientGroup.congr _ _ a
    (characteristic_iff_map_eq.mp inferInstance a)
  have hd (x : G) : d (f x) = f (a x) := rfl
  have hv' : d (f v) = f v := congrArg (fun w : A G i => w.toMul.val) hu
  obtain ⟨x,he,hx⟩ := lift_fixed (Fact.out : q.Prime) hp hpq hG a ha f mk_surjective (f v)
    (fun x hx => by rw [← hd,hx,hv'])
  have hx' : x / v ∈ series G (i+1) := QuotientGroup.eq_iff_div_mem.mp hx
  have hm : x ∈ series G i := by
    simpa using (series G i).mul_mem
      ((⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ i) hx') hv
  exact ⟨x,hm,he,congrArg Additive.ofMul (Subtype.ext hx)⟩

lemma fixed_ray {t : ZMod q} (hx : x ∈ series G i) (he : a x = x) :
    Pure a (0 : ZMod q) (ray t (atom i x hx)) := by
  refine ⟨ray_sum _ _,fun s => ?_⟩
  have hh : onR a (atom i x hx) = atom i x hx := by
    rw [onR_atom,atom_eq,he,div_self']; exact one_mem _
  rw [add_zero,ray_apply,map_sub,hh]; split_ifs <;> simp [hh]

lemma zero_coordinates (z : B a q) (h : deg z = 0) (s : ZMod q) (i : ℕ) :
    onLayer a i (vec z s i) = vec z s i := by
  have he : onR a (vec z s) = vec z (s + deg z) := z.property.2 _
  rw [h,add_zero] at he
  exact congrFun he i

abbrev Neutral (a : MulAut G) (q : ℕ) [Fact q.Prime] := {x : B a q // deg x = 0}

def zeroLetter (a : MulAut G) (q : ℕ) [Fact q.Prime] : Neutral a q :=
  ⟨⟨(0,0), by constructor <;> simp⟩,rfl⟩

lemma ext_letter {u v : B a q} (hd : deg u = deg v) (hv : vec u = vec v) : u = v :=
  Subtype.ext (Prod.ext hd hv)

lemma neutral_small [Finite G] (hc : series G (r + 1) = ⊥) (hp : p.Prime) (hpq : p ≠ q)
    (hG : IsPGroup p G) (ha : a ^ q = 1) (hn : Nat.card {x // a x = x} ≤ n) :
    Finite (Neutral a q) ∧ Nat.card (Neutral a q) ≤ (n ^ (r+1)) ^ q := by
  classical
  have h (z : Neutral a q) (s : ZMod q) (i : Fin (r+1)) :
      ∃ x : {x // a x = x}, ∃ hx : x.val ∈ series G i.val,
        piece _ _ hx = vec z.val s i.val := by
    obtain ⟨x,hx,hf,he⟩ := fixed_piece hp hpq hG ha _ (zero_coordinates z.val z.property s i.val)
    exact ⟨⟨x,hf⟩,hx,he⟩
  choose f hf using h
  have hi : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply ext_letter (x.property.trans y.property.symm)
    funext s i
    by_cases hle : i < r+1
    · let j : Fin (r+1) := ⟨i,hle⟩
      obtain ⟨u,hu⟩ := hf x s j
      obtain ⟨v,hv⟩ := hf y s j
      have huve : (f x s j).val = (f y s j).val := by rw [hxy]
      refine hu.symm.trans (Eq.trans ?_ hv)
      exact congrArg Additive.ofMul (Subtype.ext (congrArg (mk' (series G (j.val+1))) huve))
    exact (piece_high hc (by omega : r < i) _).trans (piece_high hc (by omega : r < i) _).symm
  refine ⟨Finite.of_injective _ hi, (Nat.card_le_card_of_injective _ hi).trans ?_⟩
  rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_zmod]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hn _) _

lemma fixed_output [Finite G] (hc : series G (r + 1) = ⊥) (hp : p.Prime) (hpq : p ≠ q)
    (hG : IsPGroup p G) (ha : a ^ q = 1) (z : B a q) (hz : deg z = 0)
    (f : E q G →+ E q G) (hf : f (vec z) ≠ 0) :
    ∃ (i : ℕ) (_ : i ≤ r) (x : G) (hx : x ∈ series G i) (t : ZMod q),
      a x = x ∧ f (vec (mode hc ha 0 t x hx)) ≠ 0 := by
  have hcop := (Nat.coprime_primes hp (Fact.out : q.Prime)).mpr hpq
  by_contra! h
  apply hf
  apply cancel_q hcop hG
  rw [← map_nsmul,← ray_sum_vec (vec z) z.property.1,map_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [decompose hc (vec z t)]
  rw [map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨x,hx,hax,he⟩ := fixed_piece hp hpq hG ha _ (zero_coordinates z hz t i)
  have hh := h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) x hx t hax
  rw [mode_def,proj_of_pure (fixed_ray hx hax),ite_eq_left rfl,map_nsmul] at hh
  rw [atom,rep_spec,← he]
  exact cancel_q hcop hG hh

lemma fixed_first [Finite G] (hp : p.Prime) (hpq : p ≠ q) (hG : IsPGroup p G)
    (ha : a ^ q = 1) (hg : ∀ x, a x = x → x ∈ series G 1) {v : R G}
    (hf : onR a v = v) (hv : ∀ i, i ≠ 0 → v i = 0) : v = 0 := by
  funext i
  by_cases hi : i = 0
  · subst i
    obtain ⟨x,hx,hax,he⟩ := fixed_piece hp hpq hG ha (v 0) (congrFun hf 0)
    have hh := congrFun ((atom_zero hx).mpr (hg x hax)) 0
    rw [atom,Pi.single_eq_same,he] at hh
    exact hh
  exact hv i hi

lemma mode_zero [Finite G] (hc : series G (r + 1) = ⊥) (hp : p.Prime) (hpq : p ≠ q)
    (hG : IsPGroup p G) (ha : a ^ q = 1) (hg : ∀ x, a x = x → x ∈ series G 1)
    (y : G) : vec (mode hc ha 0 0 y (show y ∈ series G 0 from mem_top y)) = 0 := by
  let z := mode hc ha 0 0 y (show y ∈ series G 0 from mem_top y)
  funext s
  apply fixed_first hp hpq hG ha hg
  · funext i; exact zero_coordinates z rfl s i
  intro i hi
  rw [mode_def,proj_apply,Finset.sum_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [ray_apply,map_sub,Pi.sub_apply]
  have hy : y ∈ series G 0 := mem_top y
  have ht : turn a t (atom 0 y hy) i = 0 := by
    change (⇑(onR a))^[t.val] (atom 0 y hy) i = 0
    exact (congrFun (onR_pow a hy t.val) i).trans (Pi.single_eq_of_ne hi _)
  rw [ht,sub_zero]
  split_ifs
  · rw [map_nsmul,Pi.smul_apply,ht,smul_zero]
  · rw [map_zero]; rfl

lemma neutral_pair [Finite G] (hc : series G (r + 1) = ⊥) (hp : p.Prime) (hpq : p ≠ q)
    (hG : IsPGroup p G) (ha : a ^ q = 1) (hg : ∀ x, a x = x → x ∈ series G 1)
    (H : Subgroup G) (hs : Stable a H) (hi : H.index ≤ b) (hbad : ¬Drop a r b)
    (z : B a q) (hz : deg z = 0) (f : E q G →+ E q G) (hf : f (vec z) ≠ 0) :
    ∃ (u : B a q) (y : G) (_ : y ∈ H) (d : ZMod q), d ≠ 0 ∧ deg u = -d ∧
      f (conv r (vec u) (vec (mode hc ha d 0 y (show y ∈ series G 0 from mem_top y)))) ≠ 0 := by
  obtain ⟨i,hil,x,hx,t,hax,hf⟩ := fixed_output hc hp hpq hG ha z hz f hf
  have hmem : x ∈ H.lowerCentralSeries i := by
    by_contra h; exact hbad ⟨H,hs,hi,i,hil,x,hx,hax,h⟩
  cases i with
  | zero =>
    have he := (atom_zero hx).mpr (hg _ hax)
    rw [mode_def,he,map_zero,map_zero,map_zero] at hf
    contradiction
  | succ i =>
    obtain ⟨x',hx',y,hy,l,k,he,hf'⟩ := mode_step (i := i) (z := x) hc ha
      ((Nat.coprime_primes hp (Fact.out : q.Prime)).mpr hpq) hG H 0 t hmem f hf
    refine ⟨mode hc ha l t x' hx',y,hy,k,?_,eq_neg_of_add_eq_zero_left he.symm,hf'⟩
    rintro rfl
    rw [mode_zero hc hp hpq hG ha hg] at hf'
    apply hf'
    exact (congrArg f (map_zero (left r (vec (mode hc ha l t x' hx'))))).trans (map_zero f)

lemma choose_fin {ι X : Type} [Finite ι] (P : ι → X → Prop) :
    ∃ S : Finset X, S.card ≤ Nat.card ι ∧ ∀ i, (∃ x, P i x) → ∃ x ∈ S, P i x := by
  classical
  let I := {i : ι // ∃ x, P i x}
  let : Fintype I := Fintype.ofFinite _
  let f (i : I) := i.property.choose
  refine ⟨Finset.univ.image f, ?_, fun i h => ⟨f ⟨i,h⟩, Finset.mem_image.mpr
    ⟨⟨i,h⟩,Finset.mem_univ _,rfl⟩,h.choose_spec⟩⟩
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ,← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (fun i : I => i.val) Subtype.val_injective

def cost (m r : ℕ) := (r+1) * (m+1)^r

lemma test_words {X : Type} (F : Finset X) (r m : ℕ) (hm : F.card ≤ m) :
    ∃ W : Finset (List X), W.card ≤ cost m r ∧
      ∀ w : List X, (∀ x ∈ w, x ∈ F) → w.length ≤ r → w ∈ W := by
  classical
  let T (i : ℕ) := Finset.univ.image (fun f : Fin i → F => List.ofFn (fun j => (f j).val))
  refine ⟨(Finset.range (r+1)).biUnion T, ?_, ?_⟩
  · apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _i ∈ Finset.range (r+1), (m+1)^r := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.card_image_le.trans
        rw [Finset.card_univ,← Nat.card_eq_fintype_card,Nat.card_fun,Nat.card_fin,
          Nat.card_eq_finsetCard]
        exact (Nat.pow_le_pow_left (hm.trans (Nat.le_succ m)) i).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      _ = _ := by simp [cost]
  · intro w hw hl
    refine Finset.mem_biUnion.mpr ⟨w.length,Finset.mem_range.mpr (Nat.lt_succ_of_le hl),
      Finset.mem_image.mpr ⟨fun i => ⟨w.get i, hw _ (List.get_mem _ _)⟩,Finset.mem_univ _,?_⟩⟩
    exact List.ofFn_get w

def tag (hc : series G (r + 1) = ⊥) (W : Finset (List (B a q))) (x : B a q) (w : W) :
    Neutral a q :=
  if h : deg (act (op hc) x w.val) = 0 then ⟨_,h⟩ else zeroLetter _ _

lemma detached_sub (hc : series G (r + 1) = ⊥) {x y z : B a q}
    (hv : vec z = vec x - vec y)
    {F : Finset (B a q)}
    (ht : ∀ w : List (B a q), (∀ b ∈ w, b ∈ F) → w.length ≤ r →
      deg (act (op hc) z w) = 0 → vec (act (op hc) x w) = vec (act (op hc) y w)) :
    Detached deg (op hc) live F z := by
  intro w hw hp hd
  have hh := ht w hw (bounded_length hc z w hp) hd
  rw [vec_act,vec_act] at hh
  apply hp
  rw [vec_act,hv,map_sub,hh,sub_self]

lemma detached_tags (hc : series G (r + 1) = ⊥) {x y z : B a q}
    (hx : deg x = deg z) (hy : deg y = deg z) (hv : vec z = vec x - vec y)
    {F : Finset (B a q)} {W : Finset (List (B a q))}
    (hw : ∀ w : List (B a q), (∀ b ∈ w, b ∈ F) → w.length ≤ r → w ∈ W)
    (he : tag hc W x = tag hc W y) : Detached deg (op hc) live F z := by
  apply detached_sub hc hv
  intro w h hl hd
  have hδ := (calculus (a := a) (q := q) hc).act_degree
  have hx0 : deg (act (op hc) x w) = 0 := by rw [hδ,hx,← hδ,hd]
  have hy0 : deg (act (op hc) y w) = 0 := by rw [hδ,hy,← hδ,hd]
  have hh := congrFun he ⟨w,hw w h hl⟩
  unfold tag at hh
  dsimp only at hh
  rw [dite_eq_left hx0,dite_eq_left hy0] at hh
  exact congrArg vec (Subtype.mk.inj hh)

lemma detached_diff (hc : series G (r + 1) = ⊥) {x y z : B a q}
    (hx : deg x = deg z) (hy : deg y = deg z) (hv : vec z = vec x - vec y)
    {F : Finset (B a q)} (hx' : Detached deg (op hc) live F x)
    (hy' : Detached deg (op hc) live F y) : Detached deg (op hc) live F z := by
  apply detached_sub hc hv
  intro w h _ hd
  have hδ := (calculus (a := a) (q := q) hc).act_degree
  have h0 (v : B a q) (he : deg v = deg z) (h' : Detached deg (op hc) live F v) :
      vec (act (op hc) v w) = 0 := by
    by_contra hv
    exact h' w h hv (by rw [hδ,he,← hδ,hd])
  rw [h0 _ hx hx',h0 _ hy hy']

def difference (x y : B a q) (he : deg y = deg x) : B a q :=
  ⟨(deg x,vec x - vec y),by
    have hx : Pure a (deg x) (vec x) := x.property
    have hy : Pure a (deg x) (vec y) := he ▸ (show Pure a (deg y) (vec y) from y.property)
    constructor
    · simp only [Pi.sub_apply,Finset.sum_sub_distrib,hx.1,hy.1,sub_zero]
    · intro t
      simp only [Pi.sub_apply,map_sub,hx.2,hy.2]⟩

lemma corrections (hc : series G (r + 1) = ⊥) [Finite (Neutral a q)]
    (hn : Nat.card (Neutral a q) ≤ n) (F : Finset (B a q)) {m : ℕ} (hm : F.card ≤ m) :
    ∃ T : Finset (B a q), T.card ≤ q * n ^ cost m r ∧
      ∀ x, ∃ y ∈ T, ∃ he : deg y = deg x, Detached deg (op hc) live F (difference x y he) := by
  obtain ⟨W,hw,hmem⟩ := test_words F r m hm
  let f : B a q → ZMod q × (W → Neutral a q) := fun x => (deg x,tag hc W x)
  obtain ⟨S,hs,h⟩ := choose_fin (fun u x => f x = u)
  refine ⟨S,hs.trans ?_,?_⟩
  · rw [Nat.card_prod,Nat.card_zmod,Nat.card_fun,Nat.card_eq_finsetCard]
    have hp := (Nat.card_pos_iff.mpr ⟨⟨zeroLetter a q⟩,inferInstance⟩).trans_le hn
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right hp hw))
  · intro x
    obtain ⟨y,hy,he⟩ := h (f x) ⟨x,rfl⟩
    obtain ⟨hd,ht⟩ := Prod.mk.inj he
    exact ⟨y,hy,hd,detached_tags (x := x) (y := y) (z := difference x y hd)
      hc rfl hd rfl hmem ht.symm⟩

def gen (hc : series G (r + 1) = ⊥) (ha : a ^ q = 1) (d : ZMod q) (y : G) :=
  mode hc ha d 0 y (show y ∈ series G 0 from mem_top _)

lemma gen_div (hc : series G (r + 1) = ⊥) (ha : a ^ q = 1) (d : ZMod q) (x y : G) :
    vec (gen hc ha d (x/y)) = vec (gen hc ha d x) - vec (gen hc ha d y) := by
  have hx : x ∈ series G 0 := mem_top x
  have hy : y ∈ series G 0 := mem_top y
  rw [div_eq_mul_inv]
  unfold gen
  rw [mode_def,mode_def,mode_def,atom_mul hx (inv_mem hy),atom_inv hy,map_add,map_neg,
    map_add,map_neg,sub_eq_add_neg]

def indexCost (q n r m : ℕ) := ((n ^ cost m r) ^ q) ^ q

lemma small_kernel (hc : series G (r + 1) = ⊥) (ha : a ^ q = 1) [Finite (Neutral a q)]
    (hn : Nat.card (Neutral a q) ≤ n) (F : Finset (B a q)) {m : ℕ} (hm : F.card ≤ m) :
    ∃ H : Subgroup G, Stable a H ∧ H.index ≤ indexCost q n r m ∧
      ∀ y ∈ H, ∀ d, Detached deg (op hc) live F (gen hc ha d y) := by
  classical
  obtain ⟨W,hw,hmem⟩ := test_words F r m hm
  let test (x : G) := ∀ k : ℕ, ∀ d : ZMod q, Detached deg (op hc) live F (gen hc ha d ((a^k) x))
  have one : test 1 := by
    intro k d w _ h
    exfalso
    apply h
    rw [vec_act,map_one,gen,mode_def,atom_one,map_zero,map_zero,map_zero]
  have div (x : G) (hx : test x) (y : G) (hy : test y) : test (x*y⁻¹) := by
    intro k d
    rw [← div_eq_mul_inv,map_div]
    exact detached_diff (x := gen hc ha d ((a^k) x)) (y := gen hc ha d ((a^k) y))
      (z := gen hc ha d ((a^k) x / (a^k) y)) hc rfl rfl (gen_div hc ha d _ _) (hx _ _) (hy _ _)
  let H := Subgroup.ofDiv {x | test x} ⟨1,one⟩ div
  refine ⟨H,?_,?_,fun y hy d => (show test y from hy) 0 d⟩
  · intro y hy
    change test (a y)
    intro k d
    have ht := (show test y from hy) (k+1) d
    rw [pow_succ] at ht
    exact ht
  let f (x : G) (k : Fin q) (d : ZMod q) := tag hc W (gen hc ha d ((a^k.val) x))
  have he (x y : G) (heq : f x = f y) : x/y ∈ H := by
    change test (x/y)
    intro k d
    let i : Fin q := ⟨k % q,Nat.mod_lt _ (Fact.out : q.Prime).pos⟩
    have hi : a ^ k = a ^ i.val := by
      calc
        _ = a ^ (k % q + q * (k / q)) := by rw [Nat.mod_add_div]
        _ = _ := by rw [pow_add,pow_mul,ha,one_pow,mul_one]
    rw [map_div,hi]
    exact detached_tags (x := gen hc ha d ((a^i.val) x)) (y := gen hc ha d ((a^i.val) y))
      (z := gen hc ha d ((a^i.val) x / (a^i.val) y)) hc rfl rfl (gen_div hc ha d _ _) hmem
      (congrFun (congrFun heq i) d)
  let encode (u : G ⧸ H) := f u.out⁻¹
  have hinj : Function.Injective encode := by
    intro u v h
    have he' : u.out⁻¹ * v.out ∈ H := by simpa [div_eq_mul_inv] using he u.out⁻¹ v.out⁻¹ h
    exact (Quotient.out_eq u).symm.trans ((QuotientGroup.eq.mpr he').trans (Quotient.out_eq v))
  rw [index_eq_card]
  apply (Nat.card_le_card_of_injective encode hinj).trans
  rw [Nat.card_fun,Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_zmod,Nat.card_eq_finsetCard]
  have hp := (Nat.card_pos_iff.mpr ⟨⟨zeroLetter a q⟩,inferInstance⟩).trans_le hn
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left
    ((Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right hp hw)) _) _

def totalCost (q n r m : ℕ) := indexCost q n r (m + q * n ^ cost m r)

lemma detached_pair [Finite G] (hc : series G (r + 1) = ⊥) (hp : p.Prime) (hpq : p ≠ q)
    (hG : IsPGroup p G) (ha : a ^ q = 1) (hg : ∀ x, a x = x → x ∈ series G 1)
    [Finite (Neutral a q)] (hn : Nat.card (Neutral a q) ≤ n)
    {m : ℕ} (hbad : ¬Drop a r (totalCost q n r m))
    (F : Finset (B a q)) (hm : F.card ≤ m) :
    ∀ (z : B a q) (w : List (B a q)), deg z = 0 → live (act (op hc) z w) →
      ∃ x y : B a q, Detached deg (op hc) live F x ∧ Detached deg (op hc) live F y ∧
        deg x ≠ 0 ∧ deg y = -deg x ∧ live (act (op hc) (op hc x y) w) := by
  classical
  obtain ⟨T,hT,hrep⟩ := corrections hc hn F hm
  obtain ⟨H,hs,hi,hH⟩ := small_kernel hc ha hn (F ∪ T) ((Finset.card_union_le _ _).trans
    (Nat.add_le_add hm hT))
  intro z w hz h
  unfold live at h
  rw [vec_act] at h
  obtain ⟨u,y,hy,d,hd,hu,hh⟩ := neutral_pair hc hp hpq hG ha hg H hs hi hbad z hz (post r w) h
  obtain ⟨s,hs',he,ht⟩ := hrep u
  let v := gen hc ha d y
  have hv : Detached deg (op hc) live (F ∪ T) v := hH y hy d
  have hzero : vec (op hc v s) = 0 := by
    by_contra hne
    have hnz := hv [s] (by simpa using Finset.mem_union_right F hs') hne
    apply hnz
    rw [act_cons,act_nil,deg_op,he,hu]
    exact add_neg_cancel d
  have hz' : conv r (vec s) (vec v) = 0 := by
    rw [conv_skew hc]; exact (congrArg Neg.neg hzero).trans neg_zero
  refine ⟨difference u s he,v,ht,fun l hl => hv l (fun i hi => Finset.mem_union_left _ (hl i hi)),
    ?_,?_,?_⟩
  · change deg u ≠ 0
    rw [hu]; exact neg_ne_zero.mpr hd
  · change d = -deg u
    rw [hu,neg_neg]
  · unfold live
    rw [vec_act,vec_op]
    change post r w (right r (vec v) (vec u - vec s)) ≠ 0
    rw [map_sub,show right r (vec v) (vec s) = 0 from hz',sub_zero]
    exact hh

lemma seeds_small [Finite G] (hc : series G (r + 1) = ⊥) (hp : p.Prime) (hpq : p ≠ q)
    (hG : IsPGroup p G) (ha : a ^ q = 1) (hg : ∀ x, a x = x → x ∈ series G 1)
    [Finite (Neutral a q)] (hn : Nat.card (Neutral a q) ≤ n)
    {m : ℕ} (hbad : ¬Drop a r (totalCost q n r m))
    (F : Finset (B a q)) (hm : F.card ≤ m) :
    ∃ S : Finset (B a q), S.card ≤ 2*n ∧ Seeds deg (op hc) live F S := by
  classical
  let GoodPair (z : Neutral a q) (p : B a q × B a q) :=
    Detached deg (op hc) live F p.1 ∧ Detached deg (op hc) live F p.2 ∧
    deg p.1 ≠ 0 ∧ deg p.2 = -deg p.1 ∧ op hc p.1 p.2 = z.val
  obtain ⟨T,hT,hcT⟩ := choose_fin GoodPair
  let U := T.filter (fun p => ∃ z, GoodPair z p)
  have hu := (Finset.card_filter_le T (fun p => ∃ z, GoodPair z p)).trans (hT.trans hn)
  let S := U.image Prod.fst ∪ U.image Prod.snd
  refine ⟨S,?_,?_,?_⟩
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le.trans hu)
      (Finset.card_image_le.trans hu))
  · intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨_,z,hz⟩ := Finset.mem_filter.mp hp
      exact hz.1
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨_,z,hz⟩ := Finset.mem_filter.mp hp
    exact hz.2.1
  · intro z w hz h
    obtain ⟨x,y,hx,hy,hd,he,hh⟩ := detached_pair hc hp hpq hG ha hg hn hbad F hm z w hz h
    let z' : Neutral a q := ⟨op hc x y, by rw [deg_op,he,add_neg_cancel]⟩
    obtain ⟨p,hp,hp'⟩ := hcT z' ⟨(x,y),hx,hy,hd,he,rfl⟩
    have hpu : p ∈ U := Finset.mem_filter.mpr ⟨hp,z',hp'⟩
    obtain ⟨_,_,hd',he',heq⟩ := hp'
    exact ⟨p.1,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hpu),
      p.2,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hpu),hd',he',by rw [heq]; exact hh⟩

end
end Graded

open PrimeWords

/- For a prescribed class, resistance to a bounded-index
fixed-point drop gives a nonzero homogeneous product with fresh representatives. -/
lemma robust_model (hq : q.Prime) (hp : p.Prime) (hpq : p ≠ q)
    (r n : ℕ) (hr : 2 ≤ r) :
    letI : Fact q.Prime := ⟨hq⟩
    ∃ b : ℕ, ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
      ∀ a : MulAut G, a ^ q = 1 → Nat.card {x : G // a x = x} ≤ n →
      series G (r + 1) = ⊥ → series G r ≠ ⊥ →
      (∀ x : G, a x = x → x ∈ series G 1) → Monolithic a r →
      (∀ x ∈ center G, a x = x → x = 1) →
      (q = 3 → ¬ MonoidHom.FixedPointFree a) → ¬ Drop a r b →
      ∃ (B : Type) (δ : B → ZMod q) (br : B → B → B) (nz : B → Prop),
        Calculus δ br nz ∧ (∃ m, Rich δ br nz m) ∧
          ∃ (x : B) (w : List B), w.length = r ∧ nz (act br x w) := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  let N := (n ^ (r+1)) ^ q
  let m := r + 2*N
  let K := (q * (2*q) + 2) * m
  refine ⟨Graded.totalCost q N r K, ?_⟩
  intro G _ _ hG a ha hn hc hne hg _ _ _ hbad
  obtain ⟨hfin,hcard⟩ := Graded.neutral_small hc hp hpq hG ha hn
  let : Fintype (Graded.Neutral a q) := Fintype.ofFinite _
  refine ⟨Graded.B a q,Graded.deg,Graded.op hc,Graded.live,Graded.calculus hc,
    ⟨m,?_,?_,?_⟩,Graded.long_product hc ha ((Nat.coprime_primes hp hq).mpr hpq) hG hne⟩
  · refine ⟨Finset.univ.image (fun z : Graded.Neutral a q => z.val),?_,
      fun z hz => Finset.mem_image.mpr ⟨⟨z,hz⟩,Finset.mem_univ _,rfl⟩⟩
    apply Finset.card_image_le.trans
    rw [Finset.card_univ,← Nat.card_eq_fintype_card]
    exact hcard.trans (by change N ≤ r + 2*N; omega)
  · exact fun x w hw => (Graded.bounded_length hc x w hw).trans (Nat.le_add_right _ _)
  · intro F hf
    obtain ⟨S,hs,he⟩ := Graded.seeds_small (m := K) hc hp hpq hG ha hg hcard hbad F hf
    exact ⟨S,hs.trans (Nat.le_add_left _ _),he⟩

theorem odd_prime_test (hq : q.Prime) :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ p n : ℕ, p.Prime → p ≠ q →
      ∃ b, PrimeTest q p c n b ∧ PrimeTest q p (c + 1) n b := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨N,hN⟩ := quiet_bound q
  refine ⟨3 * N + 2, by omega, ?_⟩
  intro p n hp hpq
  have bound (r : ℕ) (hr : 3 * N + 2 ≤ r) : ∃ b, ∀ t ≥ b, PrimeTest q p r n t := by
    obtain ⟨b,hb⟩ := robust_model hq hp hpq r n (by omega)
    refine ⟨b, ?_⟩
    intro t ht G _ _ hG a ha hn hbot hne hg hm hf h3
    by_contra hdrop
    have hbad : ¬ Drop a r b := by
      rintro ⟨K,hs,hi,hw⟩
      exact hdrop ⟨K,hs,hi.trans ht,hw⟩
    obtain ⟨B,δ,br,nz,H,hw,x,w,he,hx⟩ := hb G hG a ha hn hbot hne hg hm hf h3 hbad
    obtain ⟨m,hm'⟩ := hw
    have hb' := full_bound (N := N) hN H (rich_witnesses H hm') x w hx
    omega
  obtain ⟨b,hb⟩ := bound _ le_rfl
  obtain ⟨b',hb'⟩ := bound _ (Nat.le_succ _)
  exact ⟨max b b',hb _ (le_max_left _ _),hb' _ (le_max_right _ _)⟩

theorem two_step (n : ℕ) : LocalStep 2 2 n ((n ^ 2) ^ n) := by
  intro p hp hpq G _ _ hG a ha hn h3 h2 hfix
  obtain ⟨d, _, hd, hl, hcard⟩ := quotient_data Nat.prime_two hp hpq hG a ha 2
  let f := mk' (series G 2)
  have hf : Function.Surjective f := mk_surjective
  have hc : series (G ⧸ series G 2) 2 = ⊥ := series_quot_bot _
  have hi : ∀ x, x * d x ∈ series (G ⧸ series G 2) 1 := by
    intro z
    obtain ⟨x, rfl⟩ := hf z
    rw [show d (f x) = f (a x) from hd x, ← map_mul, ← series_map f hf]
    exact mem_map.mpr ⟨_, inv_mod_comm hp hpq hG a ha hfix x, rfl⟩
  obtain ⟨U, hu, hiu, hu'⟩ := small_centralizer d hc hi (hcard.trans hn)
  have hk : f.ker ≤ center G := by
    rw [show f.ker = series G 2 from ker_mk' _]
    simpa only [coe_top, centralizer_univ] using
      commutator_eq_bot_iff_le_centralizer.mp (show ⁅series G 2, ⊤⁆ = ⊥ from h3)
  let K := U.comap f
  have hK : ⁅K, K⁆ ≤ center G := center_derived K (transfer_central f hf hk U hu')
  refine ⟨K, fun x hx => ?_, (U.index_comap_of_surjective hf).trans_le hiu, 1, by decide, ?_⟩
  · change f (a x) ∈ U
    rw [← show d (f x) = f (a x) from hd x]
    exact hu _ hx
  by_contra! h
  apply h2
  apply lowerCentralSeries_succ_eq_bot
  intro z hz
  have hz' : f z ∈ series (G ⧸ series G 2) 1 := by
    rw [← series_map f hf]; exact mem_map.mpr ⟨_, hz, rfl⟩
  obtain ⟨x, hx, he⟩ := hl _ (class_two_fixed d hc hi _ hz')
  have hm : x / z ∈ center G := hk (by rw [MonoidHom.mem_ker, map_div,
    show f x = f z from he, div_self'])
  have hxc : x ∈ center G := hK (h x (hfix x hx) hx)
  simpa using (center G).mul_mem ((center G).inv_mem hm) hxc

lemma displacement {A : Type} [CommGroup A] [Finite A] (hA : IsPGroup p A)
    (hpq : p.Coprime q) (d : MulAut A) (hd : d ^ q = 1) :
    ∃ U : Subgroup A, Stable d U ∧ U.index ≤ Nat.card {x // d x = x} ∧
      ∀ x ∈ U, d x = x → x = 1 := by
  let D : A →* A := d.toMonoidHom / MonoidHom.id _
  refine ⟨D.range, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨d x, (map_div d (d x) x).symm⟩
  · rw [index_range]
    apply Nat.card_le_card_of_injective (fun x : D.ker =>
      (⟨x.val, div_eq_one.mp (MonoidHom.mem_ker.mp x.property)⟩ : {x // d x = x}))
    exact fun _ _ he => Subtype.ext (Subtype.mk.inj he)
  · rintro z ⟨x, hx⟩ hz
    have hdx : d x = z * x := div_eq_iff_eq_mul.mp hx
    have he (k : ℕ) : (d^k) x = z^k * x := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', pow_succ]
        change d ((d^k) x) = _
        rw [ih, map_mul, map_pow, hz, hdx, mul_assoc]
    apply (hA.powEquiv hpq).injective
    rw [IsPGroup.powEquiv_apply, IsPGroup.powEquiv_apply, one_pow]
    apply mul_right_cancel (b := x)
    rw [← he, hd, one_mul]; rfl

lemma generator_drop (hq : q.Prime) (hp : p.Prime) (hpq : p ≠ q) (hG : IsPGroup p G)
    (a : MulAut G) (ha : a ^ q = 1) (hn : Nat.card {x // a x = x} ≤ n)
    (h : ¬ ∀ x, a x = x → x ∈ series G 1) : Drop a c n := by
  obtain ⟨d, hd, he, _, hi⟩ := quotient_data hq hp hpq hG a ha 1
  let : CommGroup (G ⧸ series G 1) := inferInstanceAs (CommGroup (Group.Abelianization G))
  obtain ⟨U, hu, hb, hx⟩ := displacement (A := G ⧸ series G 1) (hG.to_quotient (series G 1))
    ((Nat.coprime_primes hp hq).mpr hpq) d hd
  push Not at h
  obtain ⟨x, hax, hnx⟩ := h
  let f := mk' (series G 1)
  have hf : Function.Surjective f := mk_surjective
  refine ⟨U.comap f, ?_, (index_comap_of_surjective _ hf).trans_le (hb.trans (hi.trans hn)),
    0, Nat.zero_le _, x, mem_top _, hax, ?_⟩
  · intro z hz
    change f (a z) ∈ U
    rw [← show d (f z) = f (a z) from he z]
    exact hu _ hz
  · intro hx'
    exact hnx ((QuotientGroup.eq_one_iff x).mp (hx (f x) hx' ((he x).trans (congrArg f hax))))

lemma series_quot_ne (hp : p.Prime) (hG : IsPGroup p G) (hc : series G c ≠ ⊥) :
    series (G ⧸ series G (c + 1)) c ≠ ⊥ := by
  intro he
  rw [← series_map (mk' (series G (c + 1))) mk_surjective, Subgroup.map_eq_bot_iff, ker_mk'] at he
  have hs : ∀ i, series G c ≤ series G i := by
    intro i
    induction i with
    | zero => exact le_top
    | succ i ih => exact he.trans (commutator_mono_left ih)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := nilpotent_iff_lowerCentralSeries.mp hG.isNilpotent
  exact hc (eq_bot_iff.mpr ((hs k).trans hk.le))

omit [Finite G] in
lemma lift_drop (a : MulAut G) (d : MulAut (G ⧸ series G (c + 1)))
    (hd : ∀ x : G, d ↑x = ↑(a x))
    (hl : ∀ y, d y = y → ∃ x : G, a x = x ∧ (x : G ⧸ series G (c + 1)) = y)
    (h : Drop d c b) : Drop a c b := by
  let f := mk' (series G (c + 1))
  have hf : Function.Surjective f := mk_surjective
  obtain ⟨H, hH, hi, i, hic, y, hy, hdy, hny⟩ := h
  obtain ⟨x, hx, rfl⟩ := hl y hdy
  refine ⟨H.comap f, ?_, (index_comap_of_surjective H hf).trans_le hi, i, hic, x, ?_, hx, ?_⟩
  · intro z hz
    change f (a z) ∈ H
    rw [← show d (f z) = f (a z) from hd z]
    exact hH _ hz
  · rw [← series_map f hf] at hy
    obtain ⟨z, hz, he⟩ := hy
    have hm : x / z ∈ series G (c + 1) := QuotientGroup.eq_iff_div_mem.mp he.symm
    simpa using (series G i).mul_mem ((⊤ : Subgroup G).lowerCentralSeries_antitone
      (hic.trans (Nat.le_succ c)) hm) hz
  · intro hmem
    apply hny
    rw [← map_comap_eq_self_of_surjective hf H, ← map_lowerCentralSeries]
    exact mem_map.mpr ⟨x, hmem, rfl⟩

theorem global_drop (hq : q.Prime) (step : LocalStep q c n b) (hp : p.Prime)
    (hpq : p ≠ q) (hG : IsPGroup p G) (a : MulAut G) (ha : a ^ q = 1)
    (hn : Nat.card {x : G // a x = x} ≤ n) (hc : series G c ≠ ⊥) :
    Drop a c (max b n) := by
  obtain ⟨d, hd, he, hl, hi⟩ := quotient_data hq hp hpq hG a ha (c + 1)
  refine lift_drop a d he hl ?_
  have hQ := hG.to_quotient (series G (c + 1))
  by_cases h : ∀ x, d x = x → x ∈ series _ 1
  · obtain ⟨H, hH, hb, hw⟩ := step p hp hpq _ hQ d hd (hi.trans hn)
      (series_quot_bot _) (series_quot_ne hp hG hc) h
    exact ⟨H, hH, hb.trans (le_max_left _ _), hw⟩
  obtain ⟨H, hH, hb, hw⟩ := generator_drop (c := c) hq hp hpq hQ d hd (hi.trans hn) h
  exact ⟨H, hH, hb.trans (le_max_right _ _), hw⟩

/- A finite set measuring all fixed intersections through weight `c+1`. -/
abbrev Marks (a : MulAut G) (c : ℕ) :=
  {z : Fin (c + 1) × G // a z.2 = z.2 ∧ z.2 ∈ series G z.1.val}

lemma mark_bound (a : MulAut G) (hn : Nat.card {x // a x = x} ≤ n) :
    Nat.card (Marks a c) ≤ (c + 1) * n := by
  let f : Marks a c → Fin (c + 1) × {x // a x = x} := fun z =>
    (z.val.1, ⟨z.val.2, z.property.1⟩)
  have hf : Function.Injective f := by
    rintro ⟨⟨i,x⟩, _⟩ ⟨⟨j,y⟩, _⟩ he
    obtain ⟨rfl, h⟩ := Prod.mk.inj he
    obtain rfl := Subtype.mk.inj h
    rfl
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rw [Nat.card_prod, Nat.card_fin]
  exact Nat.mul_le_mul_left _ hn

lemma restrict_data (a : MulAut G) (ha : a ^ q = 1) (H : Subgroup G) (hH : Stable a H) :
    ∃ d : MulAut H, d ^ q = 1 ∧ (∀ x : H, (d x : G) = a x) ∧
      Nat.card {y // d y = y} ≤ Nat.card {x // a x = x} := by
  let f : H →* H := (a.toMonoidHom.comp H.subtype).codRestrict H (fun x => hH _ x.property)
  have hf : Function.Injective f := fun x y he =>
    Subtype.ext (a.injective (congrArg H.subtype he))
  let d : MulAut H := MulEquiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  have he (x : H) : a (H.subtype x) = H.subtype (d x) := rfl
  refine ⟨d, ?_, fun _ => rfl, ?_⟩
  · ext x
    change H.subtype ((d ^ q) x) = H.subtype x
    rw [← pow_over d a H.subtype he, ha]; rfl
  · let g : {x // d x = x} → {y // a y = y} := fun x =>
      ⟨H.subtype x.val, (he _).trans (congrArg H.subtype x.property)⟩
    exact Nat.card_le_card_of_injective g (fun _ _ h =>
      Subtype.ext (H.subtype_injective (Subtype.mk.inj h)))

lemma lift_fixed_series {Y : Type} [Group Y] (hq : q.Prime) (hp : p.Prime)
    (hpq : p ≠ q) (hG : IsPGroup p G) (a : MulAut G) (ha : a ^ q = 1)
    (f : G →* Y) (hf : Function.Surjective f) (d : MulAut Y) (hd : ∀ x, d (f x) = f (a x))
    (i : ℕ) (y : Y) (hy : y ∈ series Y i) (he : d y = y) :
    ∃ x ∈ series G i, a x = x ∧ f x = y := by
  let H := series G i
  obtain ⟨e, heq, he', _⟩ := restrict_data a ha H (stable_series a i)
  rw [← series_map f hf] at hy
  obtain ⟨x, hx, hx'⟩ := lift_fixed hq hp hpq (hG.to_subgroup H) e heq
    (f.subgroupMap H) (f.subgroupMap_surjective H) ⟨y, hy⟩ (by
      intro x hx
      have hx' : f x.val = y := congrArg (H.map f).subtype hx
      apply Subtype.ext
      change f (e x).val = y
      rw [he', ← hd, hx', he])
  exact ⟨x, x.property, (he' _).symm.trans (congrArg H.subtype hx),
    congrArg (H.map f).subtype hx'⟩

lemma pull_drop {Y : Type} [Group Y] (hq : q.Prime) (hp : p.Prime)
    (hpq : p ≠ q) (hG : IsPGroup p G) (a : MulAut G) (ha : a ^ q = 1)
    (f : G →* Y) (hf : Function.Surjective f) (d : MulAut Y) (hd : ∀ x, d (f x) = f (a x))
    {r : ℕ} (hr : r ≤ c) (h : Drop d r b) : Drop a c b := by
  obtain ⟨H, hH, hi, i, hir, y, hy, hdy, hny⟩ := h
  obtain ⟨x, hxi, hx, rfl⟩ := lift_fixed_series hq hp hpq hG a ha f hf d hd i y hy hdy
  refine ⟨H.comap f, ?_, (index_comap_of_surjective H hf).trans_le hi, i,
    hir.trans hr, x, hxi, hx, ?_⟩
  · intro z hz
    change f (a z) ∈ H
    rw [← hd z]
    exact hH _ hz
  · intro hmem
    apply hny
    rw [← map_comap_eq_self_of_surjective hf H, ← map_lowerCentralSeries]
    exact mem_map.mpr ⟨x, hmem, rfl⟩

omit [Finite G] in
lemma monolithic_center {a : MulAut G} {r : ℕ} (hm : Monolithic a r)
    (hne : ¬ ∀ x ∈ center G, a x = x → x = 1) : ∀ z ∈ series G r, a z = z := by
  push Not at hne
  obtain ⟨x, hx, he, hx'⟩ := hne
  let N := closure ({x} : Set G)
  have hN : N ≤ center G := by rw [show N = closure ({x} : Set G) from rfl, closure_le]; simpa
  have hfix : ∀ y ∈ N, a y = y := by
    intro y hy
    obtain ⟨k, rfl⟩ := mem_closure_singleton.mp hy
    rw [map_zpow, he]
  have hs : Stable a N := fun y hy => (hfix y hy).symm ▸ hy
  have hn : N ≠ ⊥ := fun h => hx' (mem_bot.mp (h ▸ (show x ∈ N from mem_closure_singleton_self x)))
  exact fun z hz => hfix z (hm N (normal_of_le_center hN) hs hn hz)

omit [Finite G] in
lemma last_central (h : series G (c + 1) = ⊥) : series G c ≤ center G := by
  simpa only [coe_top, centralizer_univ] using
    commutator_eq_bot_iff_le_centralizer.mp (show ⁅series G c, ⊤⁆ = ⊥ from h)

omit [Finite G] in
lemma cube_aut (a : MulAut G) (ha : a ^ 3 = 1) (x : G) : a (a (a x)) = x := by
  change (a ^ 3) x = x
  rw [ha]; rfl

lemma three_commuting (a : MulAut G) (ha : a ^ 3 = 1) (hf : MonoidHom.FixedPointFree a)
    (x : G) : x * a x = a x * x := by
  have hp : (⇑a)^[3] = id := funext (cube_aut a ha)
  have h (y : G) : y * a y * a (a y) = 1 := by
    simpa [List.range_succ, Function.iterate_succ_apply', mul_assoc] using hf.prod_pow_eq_one hp y
  have hi := congrArg Inv.inv (h x⁻¹)
  simp only [map_inv, mul_inv_rev, inv_inv, inv_one] at hi
  exact (eq_inv_of_mul_eq_one_left (h x)).trans (inv_eq_of_mul_eq_one_right hi)

omit [Finite G] in
lemma commute_swap (a : MulAut G) (h : ∀ x, x * a x = a x * x) (x y : G) :
    ⁅a x, y⁆ = ⁅x, a y⁆ := by
  have he := h (x⁻¹ * y)
  rw [map_mul, map_inv] at he
  calc
    ⁅a x, y⁆ = (a x * x) * (x⁻¹ * y * ((a x)⁻¹ * a y)) * ((a y)⁻¹ * y⁻¹) := by
      rw [commutatorElement_def]; group
    _ = (x * a x) * ((a x)⁻¹ * a y * (x⁻¹ * y)) * (y⁻¹ * (a y)⁻¹) := by
      rw [he, h x, ← mul_inv_rev, h y, mul_inv_rev]
    _ = ⁅x, a y⁆ := by rw [commutatorElement_def]; group

lemma three_bracket (a : MulAut G) (ha : a ^ 3 = 1) (hf : MonoidHom.FixedPointFree a)
    (x y : G) : ⁅a x, y⁆ = a (a ⁅x, y⁆) := by
  rw [map_commutatorElement, map_commutatorElement,
    commute_swap a (three_commuting a ha hf) (a x) _, cube_aut a ha]

omit [Finite G] in
lemma central_hall_witt (h : series G 3 = ⊥) (x y z : G) :
    ⁅⁅x⁻¹, y⁆, z⁆ * ⁅⁅z⁻¹, x⁆, y⁆ * ⁅⁅y⁻¹, z⁆, x⁆ = 1 := by
  have ht (u v w g : G) : g * ⁅⁅u, v⁆, w⁆ * g⁻¹ = ⁅⁅u, v⁆, w⁆ := by
    have hc : ⁅⁅u, v⁆, w⁆ ∈ center G := last_central (c := 2) h
      (commutator_mem_commutator (commutator_mem_commutator (mem_top u) (mem_top v)) (mem_top w))
    rw [mem_center_iff.mp hc, mul_inv_cancel_right]
  have hw := conj_commutatorElement_left_commutatorElement_mul x y z
  rw [ht, mul_assoc _ z, mul_assoc _ (_ * _) z⁻¹, ht, mul_assoc _ y,
    mul_assoc _ (_ * _) y⁻¹, ht] at hw
  exact hw

lemma three_fixed_free_local (a : MulAut G) (ha : a ^ 3 = 1)
    (hf : MonoidHom.FixedPointFree a) (h : series G 3 = ⊥) : series G 2 = ⊥ := by
  have hl := three_bracket a ha hf
  have hr (x y : G) : ⁅x, a y⁆ = a (a ⁅x, y⁆) :=
    (commute_swap a (three_commuting a ha hf) x y).symm.trans (hl x y)
  have ht (x y : G) : ⁅a (a x), y⁆ = a ⁅x, y⁆ := by
    rw [hl, hl, cube_aut a ha]
  have key (x y z : G) : ⁅⁅y⁻¹, z⁆, x⁆ = 1 := by
    have h1 := congrArg a (central_hall_witt h x y z)
    rw [map_mul, map_mul, map_one] at h1
    have h2 := central_hall_witt h (a x) y z
    rw [← map_inv, hl x⁻¹, ht, hr z⁻¹, ht, hr] at h2
    exact hf _ (a.injective (mul_left_cancel (h2.trans h1.symm)))
  apply lowerCentralSeries_succ_eq_bot (n := 1)
  change _root_.commutator G ≤ center G
  rw [commutator_eq_closure, closure_le]
  rintro _ ⟨y,z,rfl⟩
  apply mem_center_iff.mpr
  intro x
  exact (commutatorElement_eq_one_iff_mul_comm.mp (by simpa using key x y⁻¹ z : ⁅⁅y,z⁆,x⁆ = 1)).symm

lemma three_fixed_free (hp : p.Prime) (hpq : p ≠ 3) (hG : IsPGroup p G)
    (a : MulAut G) (ha : a ^ 3 = 1) (hf : MonoidHom.FixedPointFree a) : series G 2 = ⊥ := by
  obtain ⟨d, hd, _, hl, _⟩ := quotient_data Nat.prime_three hp hpq hG a ha 3
  by_contra h2
  apply series_quot_ne hp hG h2
  refine three_fixed_free_local d hd ?_ (series_quot_bot _)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hl _ hy
  rw [hf _ hx]; rfl

lemma prime_le_of_drop (hp : p.Prime) (hG : IsPGroup p G) (a : MulAut G)
    (hn : Nat.card {x // a x = x} ≤ n) (h : Drop a c b) : p ≤ n := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨H, _, _, i, _, x, _, he, hx⟩ := h
  let K := closure ({x} : Set G)
  have hK : K ≠ ⊥ := by
    intro hk
    have hx1 : x = 1 := mem_bot.mp (hk ▸ (show x ∈ K from mem_closure_singleton_self x))
    exact hx (hx1.symm ▸ (H.lowerCentralSeries i).one_mem)
  have hfix : ∀ y ∈ K, a y = y := by
    intro y hy
    obtain ⟨k, rfl⟩ := mem_closure_singleton.mp hy
    rw [map_zpow, he]
  have hb : Nat.card K ≤ n := by
    refine le_trans (Nat.card_le_card_of_injective
      (fun y : K => (⟨y.val, hfix y y.property⟩ : {x // a x = x}))
      (fun _ _ h => Subtype.ext (Subtype.mk.inj h))) hn
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hG.to_subgroup K)
  have hk1 := (one_lt_card_iff_ne_bot _).mpr hK
  cases k with
  | zero => simp [hk] at hk1
  | succ k =>
    rw [hk] at hb
    exact le_trans (by simpa using Nat.pow_le_pow_right hp.pos (Nat.succ_pos k) : p ≤ p^(k+1)) hb

lemma uniform_test {B : ℕ → ℕ} (hc : 2 ≤ c)
    (hB : ∀ p, Nat.Prime p → p ≠ q → PrimeTest q p c n (B p)) :
    CenterFreeStep q c n (∑ p ∈ Finset.range (n + 1), B p) := by
  intro p hp hpq G _ _ hG a ha hn ht hne hg hm hf
  have h3 : q = 3 → ¬MonoidHom.FixedPointFree a := by
    rintro rfl hfree
    have he := three_fixed_free hp hpq hG a ha hfree
    exact hne (eq_bot_iff.mpr (((⊤ : Subgroup G).lowerCentralSeries_antitone hc).trans he.le))
  have h := hB p hp hpq G hG a ha hn ht hne hg hm hf h3
  have hpn := prime_le_of_drop hp hG a hn h
  obtain ⟨H, hs, hi, hw⟩ := h
  refine ⟨H, hs, hi.trans ?_, hw⟩
  exact Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hpn))

theorem odd_center_free (hq : q.Prime) :
    ∃ c : ℕ, ∀ n : ℕ, ∃ b, CenterFreeStep q c n b ∧ CenterFreeStep q (c + 1) n b := by
  obtain ⟨c, hc, h⟩ := odd_prime_test hq
  refine ⟨c, fun n => ?_⟩
  have hex : ∀ p : ℕ, ∃ b, p.Prime → p ≠ q →
      PrimeTest q p c n b ∧ PrimeTest q p (c + 1) n b := by
    intro p
    by_cases hp : p.Prime ∧ p ≠ q
    · obtain ⟨b, hb⟩ := h p n hp.1 hp.2
      exact ⟨b, fun _ _ => hb⟩
    exact ⟨0, fun h₁ h₂ => (hp ⟨h₁, h₂⟩).elim⟩
  choose B hB using hex
  exact ⟨_, uniform_test (B := B) hc (fun p hp hne => (hB p hp hne).1),
    uniform_test (B := B) (hc.trans (Nat.le_succ _)) (fun p hp hne => (hB p hp hne).2)⟩

lemma penultimate_fixed (hq : q.Prime) (hp : p.Prime) (hpq : p ≠ q) (hG : IsPGroup p G)
    (a : MulAut G) (ha : a ^ q = 1) (hg : ∀ x, a x = x → x ∈ series G 1)
    (ht : series G (c + 1) ≤ center G) (htf : ∀ x ∈ series G (c + 1), a x = x)
    (x : G) (hx : x ∈ series G c) (he : a x = x) : x ∈ center G := by
  have hxy (y : G) : ⁅x, y⁆ ∈ series G (c + 1) := commutator_mem_commutator hx (mem_top y)
  let e : G →* center G :=
    { toFun := fun y => ⟨⁅x, y⁆, ht (hxy y)⟩
      map_one' := Subtype.ext (commutatorElement_one_right _)
      map_mul' := by
        intro u v
        apply Subtype.ext
        change ⁅x, u * v⁆ = ⁅x, u⁆ * ⁅x, v⁆
        rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅x, u⁆ u ⁅x, v⁆,
          mem_center_iff.mp (ht (hxy v)) u]
        group }
  apply mem_center_iff.mpr
  intro y
  obtain ⟨z, hz, hz'⟩ := lift_fixed hq hp hpq hG a ha e.rangeRestrict
    e.rangeRestrict_surjective (e.rangeRestrict y) (by
      intro z hz
      apply Subtype.ext
      apply Subtype.ext
      change ⁅x, a z⁆ = ⁅x, y⁆
      have hzy : ⁅x, z⁆ = ⁅x, y⁆ := congrArg (fun t : e.range => t.val.val) hz
      calc
        _ = a ⁅x, z⁆ := by rw [map_commutatorElement, he]
        _ = _ := (htf _ (hxy z)).trans hzy)
  have h0 : e z = 1 := MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker e (hg z hz))
  have h1 : e y = 1 := (congrArg e.range.subtype hz').symm.trans h0
  exact (commutatorElement_eq_one_iff_mul_comm.mp (show ⁅x, y⁆ = 1 from
    congrArg (center G).subtype h1)).symm

lemma smaller_quotient (N : Subgroup G) (hne : N ≠ ⊥) :
    Nat.card (G ⧸ N) < Nat.card G := by
  calc
    Nat.card (G ⧸ N) = 1 * N.index := by rw [one_mul, index_eq_card]
    _ < Nat.card N * N.index := Nat.mul_lt_mul_of_pos_right
        ((one_lt_card_iff_ne_bot N).mpr hne) N.index_pos
    _ = _ := N.card_mul_index

lemma center_free_aux (hq : q.Prime) (hp : p.Prime) (hpq : p ≠ q)
    (h0 : CenterFreeStep q c n b) (h1 : CenterFreeStep q (c + 1) n b)
    (k : ℕ) (hk : Nat.card G ≤ k) (hG : IsPGroup p G) (a : MulAut G) (ha : a ^ q = 1)
    (hn : Nat.card {x // a x = x} ≤ n) (hg : ∀ x, a x = x → x ∈ series G 1)
    (r : ℕ) (ht : series G (r + 1) = ⊥) (hne : series G r ≠ ⊥)
    (hr : r = c + 1 ∨ r = c ∧ ∀ x ∈ series G r, a x = x → x = 1) : Drop a r b := by
  induction k using Nat.strong_induction_on generalizing G r with
  | ind k ih =>
    have reduce (N : Subgroup G) [N.Normal] (hs : Stable a N) (hnz : N ≠ ⊥)
        (s : ℕ) (hsr : s ≤ r) (hbot : series G (s + 1) ≤ N) (hnb : ¬series G s ≤ N)
        (hcase : s = c + 1 ∨ s = c ∧ ∀ x ∈ series G s, a x = x → x ∈ N) : Drop a r b := by
      obtain ⟨d, hd, he, hl, hcard⟩ := stable_quotient_data hq hp hpq hG a ha N hs
      let f := mk' N
      have hf : Function.Surjective f := mk_surjective
      have he' (x : G) : d (f x) = f (a x) := he x
      have heq (i : ℕ) : series (G ⧸ N) i = ⊥ ↔ series G i ≤ N := by
        rw [← series_map f hf, Subgroup.map_eq_bot_iff, show f.ker = N from ker_mk' N]
      refine pull_drop hq hp hpq hG a ha f hf d he' hsr (ih _
        ((smaller_quotient N hnz).trans_le hk) le_rfl (hG.to_quotient N) d hd
        (hcard.trans hn) ?_ s ((heq _).mpr hbot) (mt (heq _).mp hnb) ?_)
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := hl _ hy
        rw [← series_map f hf]
        exact mem_map.mpr ⟨_, hg x hx, rfl⟩
      · rcases hcase with heq' | ⟨heq', hfix⟩
        · exact Or.inl heq'
        refine Or.inr ⟨heq', fun y hy hdy => ?_⟩
        obtain ⟨x, hx, hax, rfl⟩ := lift_fixed_series hq hp hpq hG a ha f hf d he' s y hy hdy
        exact (QuotientGroup.eq_one_iff _).mpr (hfix _ hx hax)
    by_cases hm : Monolithic a r
    · by_cases hf : ∀ x ∈ center G, a x = x → x = 1
      · have hstep : CenterFreeStep q r n b := by
          rcases hr with he | ⟨he, _⟩
          · exact he.symm ▸ h1
          · exact he.symm ▸ h0
        exact hstep p hp hpq _ hG a ha hn ht hne hg hm hf
      have hfix := monolithic_center hm hf
      rcases hr with rfl | ⟨_, hfree⟩
      · have hnz : center G ≠ ⊥ := fun h => hne (eq_bot_iff.mpr ((last_central ht).trans h.le))
        have hs : Stable a (center G) := fun _ hx => characteristic_iff_le_comap.mp
          (inferInstance : (center G).Characteristic) a hx
        exact reduce (center G) hs hnz c (Nat.le_succ _) (last_central ht)
          (fun h => hne (lowerCentralSeries_succ_eq_bot _ h))
          (.inr ⟨rfl, penultimate_fixed hq hp hpq hG a ha hg (last_central ht) hfix⟩)
      · exact (hne ((eq_bot_iff_forall _).mpr (fun x hx => hfree _ hx (hfix _ hx)))).elim
    · unfold Monolithic at hm
      push Not at hm
      obtain ⟨N, hN, hs, hnz, hnb⟩ := hm
      refine reduce N hs hnz r le_rfl (ht.trans_le bot_le) hnb ?_
      rcases hr with he | ⟨he, hfree⟩
      · exact Or.inl he
      exact .inr ⟨he, fun x hx ax => by rw [hfree x hx ax]; exact N.one_mem⟩

theorem odd_step (hq : q.Prime) :
    ∃ c : ℕ, ∀ n : ℕ, ∃ b, LocalStep q c n b := by
  obtain ⟨c, hc⟩ := odd_center_free hq
  refine ⟨c + 1, fun n => ?_⟩
  obtain ⟨b, h0, h1⟩ := hc n
  refine ⟨b, ?_⟩
  intro p hp hpq G _ _ hG a ha hn ht hne hg
  exact center_free_aux hq hp hpq h0 h1 _ le_rfl hG a ha hn hg _ ht hne (.inl rfl)

lemma mark_decrease (a : MulAut G) (H : Subgroup G) (d : MulAut H)
    (hd : ∀ x : H, (d x : G) = a x)
    (hw : ∃ i ≤ c, ∃ x ∈ series G i, a x = x ∧ x ∉ H.lowerCentralSeries i) :
    Nat.card (Marks d c) < Nat.card (Marks a c) := by
  classical
  let f : Marks d c → Marks a c := fun z =>
    ⟨(z.val.1, z.val.2.val), (hd _).symm.trans (congrArg H.subtype z.property.1),
      by
        apply (lowerCentralSeries_mono z.val.1.val (show H ≤ ⊤ from le_top))
        change z.val.2.val ∈ H.lowerCentralSeries z.val.1.val
        rw [← top_subtype_lowerCentralSeries]
        exact mem_map.mpr ⟨z.val.2, z.property.2, rfl⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨i,x⟩, _⟩ ⟨⟨j,y⟩, _⟩ he
    obtain ⟨rfl, h⟩ := Prod.mk.inj (Subtype.mk.inj he)
    obtain rfl := Subtype.ext h
    rfl
  obtain ⟨i, hi, x, hx, hax, hnx⟩ := hw
  let z : Marks a c := ⟨(⟨i, Nat.lt_succ_of_le hi⟩, x), hax, hx⟩
  let : Fintype (Marks a c) := Fintype.ofFinite _
  let : Fintype (Marks d c) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem f hf (b := z) ?_
  rintro ⟨⟨⟨j, y⟩, _, hy⟩, he⟩
  obtain ⟨hj, he'⟩ := Prod.mk.inj (Subtype.mk.inj he)
  apply hnx
  rw [← top_subtype_lowerCentralSeries]
  have hji : j.val = i := congrArg Fin.val hj
  exact mem_map.mpr ⟨y, by rw [← hji]; exact hy, he'⟩

lemma descend_aux (hq : q.Prime) (step : LocalStep q c n b) (hp : p.Prime)
    (hpq : p ≠ q) (k : ℕ) (hG : IsPGroup p G) (a : MulAut G) (ha : a ^ q = 1)
    (hn : Nat.card {x : G // a x = x} ≤ n) (hk : Nat.card (Marks a c) ≤ k) :
    ∃ H : Subgroup G, H.lowerCentralSeries c = ⊥ ∧ H.index ≤ (max b n + 1) ^ k := by
  induction k using Nat.strong_induction_on generalizing G with
  | ind k ih =>
    by_cases hc : series G c = ⊥
    · exact ⟨⊤, hc, by rw [index_top]; exact Nat.one_le_pow _ _ (Nat.succ_pos _)⟩
    obtain ⟨H, hH, hi, hw⟩ := global_drop hq step hp hpq hG a ha hn hc
    obtain ⟨d, hd, he, hcard⟩ := restrict_data a ha H hH
    have hlt := (mark_decrease a H d he hw).trans_le hk
    obtain ⟨K, hK, hKi⟩ := ih _ hlt (hG.to_subgroup H) d hd (hcard.trans hn) le_rfl
    refine ⟨K.map H.subtype, by rw [← map_lowerCentralSeries, hK, Subgroup.map_bot], ?_⟩
    rw [index_map_subtype]
    refine (Nat.mul_le_mul hKi (hi.trans (Nat.le_succ _))).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) hlt

theorem descend (hq : q.Prime) (step : LocalStep q c n b) (hp : p.Prime)
    (hpq : p ≠ q) (hG : IsPGroup p G) (a : MulAut G) (ha : a ^ q = 1)
    (hn : Nat.card {x : G // a x = x} ≤ n) :
    ∃ H : Subgroup G, Subgroup.upperCentralSeries H c = ⊤ ∧
      H.index ≤ (max b n + 1) ^ ((c + 1) * n) := by
  obtain ⟨H, hH, hi⟩ := descend_aux hq step hp hpq _ hG a ha hn (mark_bound a hn)
  refine ⟨H, lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mp ?_, hi⟩
  rw [← map_eq_bot_iff_of_injective _ H.subtype_injective, top_subtype_lowerCentralSeries, hH]

/--
Resolved true: Khukhro (Math. USSR-Sb. 71, 1992) proves that a nilpotent periodic group with an
automorphism of prime order `q` having `m` fixed points has a nilpotent subgroup of index bounded in
terms of `m` and `q` and of class bounded in terms of `q`, which the abstract states is a positive
answer to 8.81(b); the Kourovka Archive answers "Yes, it does". Source: E. I. Khukhro and V. D.
Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 8.81 (B. Hartley); resolution: (a) E.
I. Khukhro, Finite p-groups admitting an automorphism of order p with a small number of fixed
points, Math. Notes 38 (1985), 867-870, https://doi.org/10.1007/BF01157528; (b) E. I. Khukhro, Lie
rings and Lie groups admitting an almost regular automorphism of prime order, Math. USSR-Sb. 71
(1992), 51-63, (a) zbMATH review Zbl 0598.20024: there are no function k(p, m) and constant c such
that every finite metabelian p-group with an automorphism of order p having p^m fixed points has a
subgroup of index at most k(p, m) and class at most c, which solves 8.81(a) in the negative; (b)
abstract: a nilpotent periodic group with an automorphism of prime order p having m fixed points has
a nilpotent subgroup of index bounded in terms of m and p and of class bounded in terms of p, a
positive answer to Hartley's Question 8.81b; Kourovka Archive of Solved Problems, Problem 8.81: a)
Not necessarily; b) Yes, it does, https://doi.org/10.1070/SM1992v071n01ABEH001390.
-/
public theorem boundedClassSubgroupBoundedIndex_holds : boundedClassSubgroupBoundedIndex := by
  have h : ∀ q : ℕ, ∃ c : ℕ, ∀ n : ℕ, ∃ b, q.Prime → LocalStep q c n b := by
    intro q
    by_cases hq : q.Prime
    · by_cases ho : q = 2
      · subst q
        exact ⟨2, fun n => ⟨_, fun _ => two_step n⟩⟩
      obtain ⟨c, hc⟩ := odd_step hq
      exact ⟨c, fun n => ⟨_, fun _ => (hc n).choose_spec⟩⟩
    exact ⟨0, fun _ => ⟨0, fun h' => (hq h').elim⟩⟩
  choose d hd using h
  choose B hB using hd
  refine ⟨d, fun n q => (max (B q n) n + 1) ^ ((d q+1)*n), ?_⟩
  intro p q hp hq hpq G _ _ hG a ha n hn
  exact descend hq (hB q n hq) hp hpq hG a (ha ▸ pow_orderOf_eq_one a) hn

end MathlibExt.GroupTheory.AlmostRegularAutomorphismPGroupKourovka8Problem81Wanted
