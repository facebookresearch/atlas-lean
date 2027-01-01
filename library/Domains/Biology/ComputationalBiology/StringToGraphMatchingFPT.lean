/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.StringToGraphMatching
public import Mathlib.Computability.Partrec
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Recursive.BitsVal

/-!
# Fixed-parameter tractability of compatibility with labels of length one

String to Graph Compatibility Matching with labels of length one is decided in fixed-parameter
time with the length of the query as parameter (`unitCompatibility_fpt`, Theorem 6 of Dondi,
Mauri and Zoppis), in the padded form of `FPTTime`: in polynomial time on the encoded instance
paired with `f (|s|)` entries `true`, for a computable function `f` of the length `|s|` of the
query.

## References

* R. Dondi, G. Mauri and I. Zoppis, *Complexity issues of string to graph approximate
  matching*, extended version of a LATA 2020 paper, arXiv:2001.01961 (2020), Section 5,
  Theorem 6 (not read; unverified).
-/

namespace WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted

open Domains.Biology.ComputationalBiology.StringToGraphMatching
open Computability MetaMathlibExt.TM2Recursive

/-! ### Bits of binary encodings -/

theorem getD_encodeNat (n r : ℕ) : (encodeNat n).getD r false = n.testBit r := by
  induction r generalizing n with
  | zero =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · rw [encodeNat_eq_cons hn.ne', Nat.testBit_zero]
      rfl
  | succ r ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [encodeNat_zero]
    · rw [encodeNat_eq_cons hn.ne', Nat.testBit_succ, ← ih]
      rfl

theorem encodeNat_bitsVal_append_true (l : List Bool) :
    encodeNat (bitsVal (l ++ [true])) = l ++ [true] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hne : bitsVal (b :: l ++ [true]) ≠ 0 := by
      intro h
      have h1 := congrArg encodeNat h
      rw [List.cons_append, bitsVal_cons] at h
      have : bitsVal (l ++ [true]) ≠ 0 := by
        intro h0
        rw [h0] at ih
        simp [encodeNat_zero] at ih
      omega
    rw [encodeNat_eq_cons hne, List.cons_append, bitsVal_cons]
    have h2 : (b.toNat + 2 * bitsVal (l ++ [true])) / 2 = bitsVal (l ++ [true]) := by
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    have h3 : decide ((b.toNat + 2 * bitsVal (l ++ [true])) % 2 = 1) = b := by
      cases b <;> simp [Nat.add_mod]
    rw [h2, h3, ih]

theorem decodeNat_append_true (l : List Bool) :
    decodeNat (l ++ [true]) = bitsVal (l ++ [true]) := by
  conv_lhs => rw [← encodeNat_bitsVal_append_true l]
  exact decode_encodeNat _

theorem getD_encodeNat_bitsVal (l : List Bool) (r : ℕ) (hr : r < l.length) :
    (encodeNat (bitsVal (l ++ [true]))).getD r false = l.getD r false := by
  rw [encodeNat_bitsVal_append_true, List.getD_append _ _ _ _ hr]

/-! ### Keys of vertices under a mask -/

-- The bits of `vb` at the positions where `mb` is true, in order.
def keyL : List Bool → List Bool → List Bool
  | [], _ => []
  | m :: ms, vb => if m then vb.headD false :: keyL ms vb.tail else keyL ms vb.tail

theorem length_keyL : ∀ (mb vb : List Bool), (keyL mb vb).length = mb.count true
  | [], _ => rfl
  | m :: ms, vb => by
    cases m <;> simp [keyL, length_keyL ms]

theorem getD_tail (l : List Bool) (r : ℕ) : l.tail.getD r false = l.getD (r + 1) false := by
  cases l <;> simp

theorem headD_eq_getD (l : List Bool) : l.headD false = l.getD 0 false := by
  cases l <;> rfl

theorem keyL_inj : ∀ (mb x y : List Bool), keyL mb x = keyL mb y →
    ∀ r, mb.getD r false = true → x.getD r false = y.getD r false
  | [], _, _, _, r, h => by simp at h
  | m :: ms, x, y, he, r, h => by
    cases m with
    | false =>
      cases r with
      | zero => simp at h
      | succ r =>
        rw [← getD_tail, ← getD_tail]
        exact keyL_inj ms x.tail y.tail (by simpa [keyL] using he) r (by simpa using h)
    | true =>
      simp only [keyL, ↓reduceIte, List.cons.injEq] at he
      cases r with
      | zero => rw [← headD_eq_getD, ← headD_eq_getD]; exact he.1
      | succ r =>
        rw [← getD_tail, ← getD_tail]
        exact keyL_inj ms x.tail y.tail he.2 r (by simpa using h)

theorem keyL_eq_flatMap : ∀ (mb vb : List Bool) (j : ℕ),
    keyL mb (vb.drop j) =
      (mb.zipIdx j).flatMap fun q => if q.1 then [vb.getD q.2 false] else []
  | [], _, _ => rfl
  | m :: ms, vb, j => by
    rw [List.zipIdx_cons, List.flatMap_cons, ← keyL_eq_flatMap ms vb (j + 1)]
    have ht : (vb.drop j).tail = vb.drop (j + 1) := by rw [List.tail_drop]
    cases m <;> simp [keyL, ht]

-- The value of a key with a closing true bit; it determines the key.
def keyVal (mb vb : List Bool) : ℕ := decodeNat (keyL mb vb ++ [true])

theorem keyVal_lt (mb vb : List Bool) : keyVal mb vb < 2 ^ (mb.count true + 1) := by
  rw [keyVal, decodeNat_append_true]
  have := bitsVal_lt (keyL mb vb ++ [true])
  simpa [length_keyL] using this

theorem keyL_eq_of_keyVal_eq {mb x y : List Bool} (h : keyVal mb x = keyVal mb y) :
    keyL mb x = keyL mb y := by
  rw [keyVal, keyVal, decodeNat_append_true, decodeNat_append_true] at h
  have := congrArg encodeNat h
  rw [encodeNat_bitsVal_append_true, encodeNat_bitsVal_append_true] at this
  exact List.append_cancel_right this


/-! ### The colour test and the walk search -/

-- A vertex may play symbol `σ` when its block of `jb` has a set bit and every set bit names a
-- position of `s` that carries `σ`.
def allowed (s : List ℕ) (mb jb : List Bool) (v σ : ℕ) : Bool :=
  (List.range s.length).any (fun c => jb.getD (keyVal mb (encodeNat v) * s.length + c) false) &&
  (List.range s.length).all (fun c =>
    !jb.getD (keyVal mb (encodeNat v) * s.length + c) false || decide (s.getD c 0 = σ))

theorem allowed_functional {s : List ℕ} {mb jb : List Bool} {v σ σ' : ℕ}
    (h : allowed s mb jb v σ = true) (h' : allowed s mb jb v σ' = true) : σ = σ' := by
  simp only [allowed, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at h h'
  obtain ⟨⟨c, hc, hb⟩, h1⟩ := h
  have e1 := h1 c hc
  have e2 := h'.2 c hc
  rw [hb] at e1 e2
  simp only [Bool.true_eq_false, false_or] at e1 e2
  rw [← e1, ← e2]

-- One layer of the walk search: the vertices that may play `σ` and, after the first layer,
-- have an arc from a vertex marked in `st.2`.
def dpStep (E : List (ℕ × ℕ)) (al : ℕ → ℕ → Bool) (st : Bool × List Bool) (σ : ℕ) :
    Bool × List Bool :=
  (false, (List.range st.2.length).map fun v =>
    al v σ && (st.1 || E.any fun e => decide (e.2 = v) && st.2.getD e.1 false))

-- A walk with arcs in `E` and vertices below `n` whose `j`-th vertex may play `t[j]`.
def GoodWalk (E : List (ℕ × ℕ)) (n : ℕ) (al : ℕ → ℕ → Bool) (t w : List ℕ) : Prop :=
  List.Forall₂ (fun x σ => al x σ = true) w t ∧ (∀ x ∈ w, x < n) ∧
    w.IsChain fun a b => (a, b) ∈ E

theorem getD_dpStep (E : List (ℕ × ℕ)) (al : ℕ → ℕ → Bool) (st : Bool × List Bool) (σ v : ℕ)
    (hv : v < st.2.length) :
    (dpStep E al st σ).2.getD v false =
      (al v σ && (st.1 || E.any fun e => decide (e.2 = v) && st.2.getD e.1 false)) := by
  unfold dpStep
  rw [List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_map, List.getElem_range]

theorem dp_fold (E : List (ℕ × ℕ)) (n : ℕ) (al : ℕ → ℕ → Bool) (t : List ℕ) (ht : t ≠ []) :
    (t.foldl (dpStep E al) (true, List.replicate n true)).1 = false ∧
    (t.foldl (dpStep E al) (true, List.replicate n true)).2.length = n ∧
    ∀ v < n, ((t.foldl (dpStep E al) (true, List.replicate n true)).2.getD v false = true ↔
      ∃ w, GoodWalk E n al t w ∧ w.getLast? = some v) := by
  induction t using List.reverseRecOn with
  | nil => exact absurd rfl ht
  | append_singleton t σ ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := t.foldl (dpStep E al) (true, List.replicate n true) with hst
    have hlen : st.2.length = n := by
      by_cases ht0 : t = []
      · subst ht0; simp [hst]
      · exact (ih ht0).2.1
    refine ⟨rfl, by simp [dpStep, hlen], fun v hv => ?_⟩
    rw [getD_dpStep _ _ _ _ _ (by omega)]
    by_cases ht0 : t = []
    · subst ht0
      simp only [List.foldl_nil] at hst
      rw [hst]
      simp only [Bool.true_or, Bool.and_true]
      constructor
      · intro h
        exact ⟨[v], ⟨List.Forall₂.cons h List.Forall₂.nil, by simpa using hv, by simp⟩, rfl⟩
      · rintro ⟨w, ⟨hf, -, -⟩, hl⟩
        rw [List.nil_append] at hf
        obtain ⟨x, rfl⟩ : ∃ x, w = [x] := by
          rcases hf with _ | ⟨hx, hnil⟩
          exact ⟨_, by cases hnil; rfl⟩
        simp only [List.getLast?_singleton, Option.some.injEq] at hl
        subst hl
        cases hf with
        | cons hx _ => exact hx
    · obtain ⟨h1, -, h3⟩ := ih ht0
      rw [h1]
      simp only [Bool.false_or, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hal, e, he, hev, hget⟩
        have heu : e.1 < n := by
          by_contra hlt
          rw [List.getD_eq_default _ _ (by omega)] at hget
          exact absurd hget (by simp)
        obtain ⟨w', ⟨hf, hb, hc⟩, hl⟩ := (h3 e.1 heu).1 hget
        refine ⟨w' ++ [v], ⟨List.rel_append hf (List.Forall₂.cons hal List.Forall₂.nil), ?_, ?_⟩,
          by simp⟩
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact hb x hx
          · simp at hx; omega
        · refine List.IsChain.append hc (List.isChain_singleton v) ?_
          intro a ha b hb'
          rw [hl, Option.mem_some_iff] at ha
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb'
          subst ha hb'
          rw [← hev]
          exact he
      · rintro ⟨w, ⟨hf, hb, hc⟩, hl⟩
        have hwl := hf.length_eq
        rw [List.length_append, List.length_singleton] at hwl
        have htake := List.forall₂_take t.length hf
        have hdrop := List.forall₂_drop t.length hf
        rw [List.take_left' rfl] at htake
        rw [List.drop_left' rfl] at hdrop
        set w' := w.take t.length with hw'
        have hsplit : w = w' ++ w.drop t.length := (List.take_append_drop _ _).symm
        obtain ⟨x, hx⟩ : ∃ x, w.drop t.length = [x] := by
          have := hdrop.length_eq
          simp only [List.length_singleton] at this
          exact List.length_eq_one_iff.1 this
        rw [hx] at hsplit hdrop
        rw [hsplit, List.getLast?_append, List.getLast?_singleton] at hl
        simp only [Option.some_or, Option.some.injEq] at hl
        subst hl
        have hal : al x σ = true := (List.forall₂_cons.1 hdrop).1
        have hw'ne : w' ≠ [] := by
          intro h0
          rw [h0] at htake
          exact ht0 (List.forall₂_nil_left_iff.1 htake)
        obtain ⟨u, hu⟩ : ∃ u, w'.getLast? = some u := by
          cases h : w'.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.1 h) hw'ne
          | some u => exact ⟨u, rfl⟩
        rw [hsplit] at hc hb
        rw [List.isChain_append] at hc
        have hux : (u, x) ∈ E := hc.2.2 u (by simp [hu]) x (by simp)
        have hun : u < n := hb u (List.mem_append_left _ (List.mem_of_getLast? hu))
        refine ⟨hal, (u, x), hux, rfl, (h3 u hun).2 ⟨w', ⟨htake, ?_, hc.1⟩, hu⟩⟩
        intro y hy
        exact hb y (List.mem_append_left _ hy)

-- Whether some walk with arcs in `E` has vertices that may play the symbols of `s` in order.
def dpRun (E : List (ℕ × ℕ)) (n : ℕ) (s : List ℕ) (al : ℕ → ℕ → Bool) : Bool :=
  s.isEmpty || (s.foldl (dpStep E al) (true, List.replicate n true)).2.any id

theorem dpRun_iff (E : List (ℕ × ℕ)) (n : ℕ) (s : List ℕ) (al : ℕ → ℕ → Bool) :
    dpRun E n s al = true ↔ ∃ w, GoodWalk E n al s w := by
  by_cases hs : s = []
  · subst hs
    simp only [dpRun, List.isEmpty_nil, Bool.true_or, true_iff]
    exact ⟨[], List.Forall₂.nil, by simp, List.isChain_nil⟩
  · obtain ⟨-, h2, h3⟩ := dp_fold E n al s hs
    have he : s.isEmpty = false := List.isEmpty_eq_false_iff.2 hs
    simp only [dpRun, he, Bool.false_or, List.any_eq_true, id_eq]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨v, hv, hget⟩ := List.getElem_of_mem hb
      have hvn : v < n := by omega
      obtain ⟨w, hw, -⟩ := (h3 v hvn).1 (by rw [List.getD_eq_getElem _ _ hv, hget])
      exact ⟨w, hw⟩
    · rintro ⟨w, hw⟩
      have hne : w ≠ [] := by
        intro h0
        rw [h0] at hw
        exact hs (List.forall₂_nil_left_iff.1 hw.1)
      obtain ⟨v, hv⟩ : ∃ v, w.getLast? = some v := by
        cases h : w.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.1 h) hne
        | some u => exact ⟨u, rfl⟩
      have hvn : v < n := hw.2.1 v (List.mem_of_getLast? hv)
      have hget := (h3 v hvn).2 ⟨w, hw, hv⟩
      rw [List.getD_eq_getElem _ _ (by omega)] at hget
      exact ⟨_, List.getElem_mem _, hget⟩


/-! ### Soundness and completeness of the colour codes -/

theorem compat_of_goodWalk {E : List (ℕ × ℕ)} {n : ℕ} {s : List ℕ} {mb jb : List Bool}
    {w : List ℕ} (h : GoodWalk E n (allowed s mb jb) s w) :
    ∀ a b : ℕ, w[a]? = w[b]? → s[a]? = s[b]? := by
  intro a b hab
  obtain ⟨hl, hall⟩ := List.forall₂_iff_get.1 h.1
  simp only [List.get_eq_getElem] at hall
  rcases Nat.lt_or_ge a w.length with ha | ha
  · have hb : b < w.length := by
      by_contra hb
      rw [List.getElem?_eq_getElem ha, List.getElem?_eq_none (by omega)] at hab
      exact absurd hab (by simp)
    rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.some.injEq] at hab
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    have h1 := hall a ha (by omega)
    have h2 := hall b hb (by omega)
    rw [hab] at h1
    exact congrArg some (allowed_functional h1 h2)
  · have hb : w.length ≤ b := by
      by_contra hb
      rw [List.getElem?_eq_none ha, List.getElem?_eq_getElem (by omega)] at hab
      exact absurd hab (by simp)
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

-- The padding length: every code needed for a query of length `k` is below it.
def padLen (k : ℕ) : ℕ := 2 ^ (2 ^ (k * k + 2) * k + 1)

theorem two_pow_size_le (n : ℕ) : 2 ^ n.size ≤ 2 * n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.size_zero]
    norm_num
  · have hs : 0 < n.size := Nat.size_pos.2 hn
    have h1 := Nat.lt_size.1 (show n.size - 1 < n.size by omega)
    have h2 : 2 ^ n.size = 2 * 2 ^ (n.size - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega

theorem lt_size_of_testBit_ne {x y n r : ℕ} (hx : x < n) (hy : y < n)
    (h : x.testBit r ≠ y.testBit r) : r < n.size := by
  rw [Nat.lt_size]
  cases hxr : x.testBit r
  · have hyr : y.testBit r = true := by
      rw [hxr] at h
      cases hyr : y.testBit r
      · exact absurd hyr.symm h
      · rfl
    exact (Nat.ge_two_pow_of_testBit hyr).trans hy.le
  · exact (Nat.ge_two_pow_of_testBit hxr).trans hx.le

theorem mul_add_inj {x y a c k : ℕ} (ha : a < k) (hc : c < k) (h : x * k + a = y * k + c) :
    x = y ∧ a = c := by
  have hk : 0 < k := by omega
  have h1 := congrArg (· / k) h
  have h2 := congrArg (· % k) h
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt ha, Nat.add_comm (y * k),
    Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hc] at h1
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha, Nat.add_comm (y * k),
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc] at h2
  omega

theorem count_mask (D : Finset ℕ) (L : ℕ) :
    ((List.range L).map fun r => decide (r ∈ D)).count true ≤ D.card := by
  have key : ∀ L, ((List.range L).map fun r => decide (r ∈ D)).count true =
      ((Finset.range L).filter (· ∈ D)).card := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [List.range_succ, List.map_append, List.count_append, ih, Finset.range_add_one,
        Finset.filter_insert]
      by_cases h : L ∈ D
      · simp only [h, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp)]
        simp [h]
      · simp only [h, ↓reduceIte]
        simp [h]
  rw [key]
  exact Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2

open Classical in
theorem exists_code (n : ℕ) (s w : List ℕ) (hw : w.length = s.length) (hn : ∀ x ∈ w, x < n)
    (hc : ∀ a b : ℕ, w[a]? = w[b]? → s[a]? = s[b]?) :
    ∃ M < 4 * n + 4, ∃ J < padLen s.length,
      List.Forall₂ (fun x σ => allowed s (encodeNat M) (encodeNat J) x σ = true) w s := by
  set k := s.length with hk
  have hcD : ∀ a < k, ∀ b < k, w.getD a 0 = w.getD b 0 → s.getD a 0 = s.getD b 0 := by
    intro a ha b hb h
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
    have := hc a b (by
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), h])
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      Option.some.injEq] at this
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega), this]
  have hnD : ∀ a < k, w.getD a 0 < n := fun a ha => by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hn _ (List.getElem_mem _)
  let rr : ℕ → ℕ → ℕ := fun a b =>
    if h : ∃ r, (w.getD a 0).testBit r ≠ (w.getD b 0).testBit r then Nat.find h else 0
  let D : Finset ℕ := ((Finset.range k ×ˢ Finset.range k).filter
    (fun ab => s.getD ab.1 0 ≠ s.getD ab.2 0)).image (fun ab => rr ab.1 ab.2)
  have hD : D.card ≤ k * k := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp
  let mask : List Bool := (List.range n.size).map fun r => decide (r ∈ D)
  let M := bitsVal (mask ++ [true])
  have hmb : encodeNat M = mask ++ [true] := encodeNat_bitsVal_append_true mask
  have hcount : (encodeNat M).count true ≤ k * k + 1 := by
    rw [hmb, List.count_append]
    have : mask.count true ≤ D.card := count_mask D n.size
    have h1 : List.count true [true] = 1 := rfl
    rw [h1]
    omega
  have hsep : ∀ a < k, ∀ b < k, keyL (encodeNat M) (encodeNat (w.getD a 0)) =
      keyL (encodeNat M) (encodeNat (w.getD b 0)) → s.getD a 0 = s.getD b 0 := by
    intro a ha b hb hkey
    by_contra hne
    have hex : ∃ r, (w.getD a 0).testBit r ≠ (w.getD b 0).testBit r := by
      by_contra hall
      push Not at hall
      exact hne (hcD a ha b hb (Nat.eq_of_testBit_eq hall))
    have hrr : rr a b = Nat.find hex := dite_eq_left_of_eq_true (eq_true hex)
    have hspec := Nat.find_spec hex
    have hrD : rr a b ∈ D := Finset.mem_image.2 ⟨(a, b), Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 ha, Finset.mem_range.2 hb⟩, hne⟩, rfl⟩
    have hrL : rr a b < n.size := by
      rw [hrr]
      exact lt_size_of_testBit_ne (hnD a ha) (hnD b hb) hspec
    have hm : (encodeNat M).getD (rr a b) false = true := by
      have hml : rr a b < mask.length := by simpa [mask] using hrL
      rw [hmb, List.getD_append mask [true] false (rr a b) hml,
        List.getD_eq_getElem _ _ hml]
      simp [mask, hrD]
    have := keyL_inj _ _ _ hkey _ hm
    rw [getD_encodeNat, getD_encodeNat, hrr] at this
    exact hspec this
  have hkv : ∀ v, keyVal (encodeNat M) v < 2 ^ (k * k + 2) := fun v =>
    (keyVal_lt _ _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  let B := 2 ^ (k * k + 2) * k
  have hB : ∀ v, ∀ c < k, keyVal (encodeNat M) v * k + c < B := fun v c hc =>
    lt_of_lt_of_le (Nat.add_lt_add_left hc _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (hkv v))
  let code : List Bool := (List.range B).map fun m =>
    decide (∃ a < k, keyVal (encodeNat M) (encodeNat (w.getD a 0)) * k + a = m)
  let J := bitsVal (code ++ [true])
  have hjb : ∀ m < B, (encodeNat J).getD m false =
      decide (∃ a < k, keyVal (encodeNat M) (encodeNat (w.getD a 0)) * k + a = m) := by
    intro m hm
    have hml : m < code.length := by simpa [code] using hm
    rw [getD_encodeNat_bitsVal code m hml, List.getD_eq_getElem _ _ hml]
    simp only [code, List.getElem_map, List.getElem_range]
  refine ⟨M, ?_, J, ?_, ?_⟩
  · have h1 : M < 2 ^ (mask ++ [true]).length := bitsVal_lt _
    have hl : (mask ++ [true]).length = n.size + 1 := by simp [mask]
    have h2 := two_pow_size_le n
    rw [hl, pow_succ] at h1
    omega
  · have h1 : J < 2 ^ (code ++ [true]).length := bitsVal_lt _
    have hl : (code ++ [true]).length = B + 1 := by simp [code]
    rw [hl] at h1
    exact h1
  · rw [List.forall₂_iff_get]
    refine ⟨hw, fun a ha ha' => ?_⟩
    simp only [List.get_eq_getElem]
    have hwa : w[a] = w.getD a 0 := (List.getD_eq_getElem _ _ ha).symm
    have hsa : s[a] = s.getD a 0 := (List.getD_eq_getElem _ _ ha').symm
    rw [hwa, hsa]
    simp only [allowed, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range]
    refine ⟨⟨a, ha', ?_⟩, fun c hc => ?_⟩
    · rw [hjb _ (hB _ _ ha')]
      exact decide_eq_true ⟨a, ha', rfl⟩
    · by_cases hbit : (encodeNat J).getD (keyVal (encodeNat M)
          (encodeNat (w.getD a 0)) * s.length + c) false = true
      · rw [hjb _ (hB _ _ hc)] at hbit
        obtain ⟨a', ha'k, he⟩ := of_decide_eq_true hbit
        obtain ⟨hkeq, hac⟩ := mul_add_inj ha'k hc he
        have := hsep a' ha'k a ha' (keyL_eq_of_keyVal_eq hkeq)
        rw [hac] at this
        rw [Bool.or_eq_true]
        exact Or.inr (decide_eq_true this)
      · rw [Bool.or_eq_true]
        left
        rw [Bool.eq_false_iff.mpr hbit]
        rfl


/-! ### The decision procedure on decoded instances -/

-- Well-formedness of an encoded instance, as a Boolean.
def wfB (i : CompatibilityInstance ℕ) : Bool :=
  decide (i.2.2.1.length = i.1) && i.2.1.all fun e => decide (e.1 < i.1) && decide (e.2 < i.1)

-- The decision procedure on a decoded instance paired with its padding.
def alg (a : CompatibilityInstance ℕ × List Bool) : Bool :=
  wfB a.1 && (List.range (4 * a.1.2.2.1.length + 4)).any fun M =>
    (List.range a.2.length).any fun J =>
      dpRun a.1.2.1 a.1.2.2.1.length a.1.2.2.2 (allowed a.1.2.2.2 (encodeNat M) (encodeNat J))

theorem wfB_iff (i : CompatibilityInstance ℕ) : wfB i = true ↔ WellFormedInstance i := by
  simp [wfB, WellFormedInstance, List.all_eq_true]

-- Compatible paths of an encoded instance as walks of numbers.
theorem exists_path_iff_exists_walk (i : CompatibilityInstance ℕ) :
    (∃ p : List (Fin i.1), IsPath (instanceGraph i) p ∧ p.length = i.2.2.2.length ∧
        ∀ a b : ℕ, p[a]? = p[b]? → i.2.2.2[a]? = i.2.2.2[b]?) ↔
      ∃ w : List ℕ, w.length = i.2.2.2.length ∧ (∀ x ∈ w, x < i.1) ∧
        w.IsChain (fun a b => (a, b) ∈ i.2.1) ∧
        ∀ a b : ℕ, w[a]? = w[b]? → i.2.2.2[a]? = i.2.2.2[b]? := by
  constructor
  · rintro ⟨p, hp, hl, hc⟩
    refine ⟨p.map Fin.val, by simpa using hl, fun x hx => ?_, ?_, fun a b hab => hc a b ?_⟩
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
      exact v.isLt
    · exact (List.isChain_map _).2 hp
    · simp only [List.getElem?_map] at hab
      exact Option.map_injective Fin.val_injective hab
  · rintro ⟨w, hl, hn, hch, hc⟩
    let p : List (Fin i.1) := w.pmap (fun x hx => (⟨x, hx⟩ : Fin i.1)) hn
    have hpw : p.map Fin.val = w := by
      simp only [p, List.map_pmap]
      exact List.pmap_eq_self.2 fun _ _ => rfl
    refine ⟨p, ?_, by simpa [p] using hl, fun a b hab => hc a b ?_⟩
    · have : (p.map Fin.val).IsChain (fun a b => (a, b) ∈ i.2.1) := by rw [hpw]; exact hch
      exact (List.isChain_map (R := fun a b => (a, b) ∈ i.2.1) Fin.val).1 this
    · rw [← hpw, List.getElem?_map, List.getElem?_map, hab]

open Classical in
theorem alg_spec (i : CompatibilityInstance ℕ) (hu : HasUnitLabels i) :
    alg (i, List.replicate (padLen i.2.2.2.length) true) = decide (IsCompatibleInstance i) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, IsCompatibleInstance]
  simp only [alg, Bool.and_eq_true, List.any_eq_true, List.mem_range, List.length_replicate,
    wfB_iff]
  refine and_congr_right fun hwf => ?_
  have hlen : i.2.2.1.length = i.1 := hwf.1
  have hσ : ∀ v : Fin i.1, (instanceLabel i v).length = 1 := by
    intro v
    have hv : (v : ℕ) < i.2.2.1.length := by rw [hlen]; exact v.isLt
    rw [instanceLabel, List.getD_eq_getElem _ _ hv]
    exact hu _ (List.getElem_mem hv)
  rw [hasCompatiblePath_iff_of_length_one hσ, exists_path_iff_exists_walk, hlen]
  constructor
  · rintro ⟨M, -, J, -, h⟩
    obtain ⟨w, hw⟩ := (dpRun_iff _ _ _ _).1 h
    exact ⟨w, hw.1.length_eq, hw.2.1, hw.2.2, compat_of_goodWalk hw⟩
  · rintro ⟨w, hl, hn, hch, hc⟩
    obtain ⟨M, hM, J, hJ, hf⟩ := exists_code i.1 i.2.2.2 w hl hn hc
    exact ⟨M, hM, J, hJ, (dpRun_iff _ _ _ _).2 ⟨w, hf, hn, hch⟩⟩


/-! ### Polynomial-time building blocks -/

section Poly

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

variable {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]

theorem foldl_or (l : List Bool) (b : Bool) : l.foldl (fun c x => c || x) b = (b || l.any id) := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.any_cons]; cases b <;> cases x <;> rfl

theorem foldl_and (l : List Bool) (b : Bool) :
    l.foldl (fun c x => c && x) b = (b && l.all id) := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.all_cons]; cases b <;> cases x <;> rfl

theorem polyFoldOr : PolyRaw (fun p : Bool × List Bool => p.2.foldl (fun c x => c || x) p.1) :=
  PolyRaw.foldl (f := fun p : Bool × Bool => p.1 || p.2) (PolyRaw.boolOp _ PolyRaw.fst PolyRaw.snd)
    (Polynomial.C 1) fun c l => by simp [PolyRaw.encode_bool]

theorem polyFoldAnd : PolyRaw (fun p : Bool × List Bool => p.2.foldl (fun c x => c && x) p.1) :=
  PolyRaw.foldl (f := fun p : Bool × Bool => p.1 && p.2) (PolyRaw.boolOp _ PolyRaw.fst PolyRaw.snd)
    (Polynomial.C 1) fun c l => by simp [PolyRaw.encode_bool]

theorem polyAny {h : α → List δ} {f : α → δ → Bool} (hh : PolyRaw h)
    (hf : PolyRaw fun p : α × δ => f p.1 p.2) : PolyRaw fun a => (h a).any (f a) := by
  have := PolyRaw.comp (PolyRaw.pair (PolyRaw.const false) (PolyRaw.listMap hh hf)) polyFoldOr
  refine this.congr fun a => ?_
  simp only [foldl_or, Bool.false_or, List.any_map]
  rfl

theorem polyAll {h : α → List δ} {f : α → δ → Bool} (hh : PolyRaw h)
    (hf : PolyRaw fun p : α × δ => f p.1 p.2) : PolyRaw fun a => (h a).all (f a) := by
  have := PolyRaw.comp (PolyRaw.pair (PolyRaw.const true) (PolyRaw.listMap hh hf)) polyFoldAnd
  refine this.congr fun a => ?_
  simp only [foldl_and, Bool.true_and, List.all_map]
  rfl

theorem polyHeadBool : PolyRaw fun l : List Bool => l.headD false :=
  PolyRaw.of_bits (PolyTime.headD false)

theorem polyHeadNat : PolyRaw fun l : List ℕ => l.headD 0 := by
  refine ⟨firstFrame, polyFirstFrame, fun l => ?_⟩
  cases l with
  | nil => rfl
  | cons x l => rw [PolyRaw.encode_cons, firstFrame_delimit]; rfl

theorem getD_eq_headD_take {β : Type} (l : List β) (r : ℕ) (d : β) :
    l.getD r d = ((l.drop r).take 1).headD d := by
  rcases Nat.lt_or_ge r l.length with hr | hr
  · rw [List.getD_eq_getElem _ _ hr, List.drop_eq_getElem_cons hr]; rfl
  · rw [List.getD_eq_default _ _ hr, List.drop_eq_nil_of_le hr]; rfl

theorem polyGetDBool {l : α → List Bool} {r : α → ℕ} (hl : PolyRaw l) (hr : PolyRaw r) :
    PolyRaw fun a => (l a).getD (r a) false :=
  ((PolyRaw.comp (PolyRaw.pair hl hr) PolyRaw.dropTakeOne).comp polyHeadBool).congr fun _ =>
    (getD_eq_headD_take _ _ _).symm

theorem polyGetDNat {l : α → List ℕ} {r : α → ℕ} (hl : PolyRaw l) (hr : PolyRaw r) :
    PolyRaw fun a => (l a).getD (r a) 0 :=
  ((PolyRaw.comp (PolyRaw.pair hl hr) PolyRaw.dropTakeOne).comp polyHeadNat).congr fun _ =>
    (getD_eq_headD_take _ _ _).symm

theorem polyMul {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a * g a :=
  PolyRaw.comp (PolyRaw.pair hf hg) BinaryNatArith.natMul_raw

theorem polyAdd {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a + g a :=
  PolyRaw.comp (PolyRaw.pair hf hg) BinaryNatArith.natAdd_raw

theorem polyEncodeNat {f : α → ℕ} (hf : PolyRaw f) : PolyRaw fun a => encodeNat (f a) :=
  PolyRaw.comp hf (PolyRaw.of_nat PolyTime.natBits)

theorem polyKeyL : PolyRaw fun p : List Bool × List Bool => keyL p.1 p.2 := by
  have hf : PolyRaw fun q : (List Bool × List Bool) × (Bool × ℕ) =>
      if q.2.1 then [q.1.2.getD q.2.2 false] else [] :=
    PolyRaw.ite (PolyRaw.comp PolyRaw.snd PolyRaw.fst)
      (PolyRaw.singleton (polyGetDBool (PolyRaw.comp PolyRaw.fst PolyRaw.snd)
        (PolyRaw.comp PolyRaw.snd PolyRaw.snd))) PolyRaw.nil
  refine (PolyRaw.listFlatMapIdx (h := fun p : List Bool × List Bool => p.1)
    (f := fun p q => if q.1 then [p.2.getD q.2 false] else []) PolyRaw.fst hf).congr fun p => ?_
  have := keyL_eq_flatMap p.1 p.2 0
  rw [List.drop_zero] at this
  rw [this]

theorem polyKeyVal : PolyRaw fun p : List Bool × List Bool => keyVal p.1 p.2 :=
  PolyRaw.comp (PolyRaw.append polyKeyL (PolyRaw.const [true])) (PolyRaw.of_bits PolyTime.bitsNat)


theorem polyAllowed {s : α → List ℕ} {mb jb : α → List Bool} {v σ : α → ℕ} (hs : PolyRaw s)
    (hmb : PolyRaw mb) (hjb : PolyRaw jb) (hv : PolyRaw v) (hσ : PolyRaw σ) :
    PolyRaw fun a => allowed (s a) (mb a) (jb a) (v a) (σ a) := by
  have hbase : PolyRaw fun a => keyVal (mb a) (encodeNat (v a)) * (s a).length :=
    polyMul (PolyRaw.comp (g := fun p : List Bool × List Bool => keyVal p.1 p.2)
      (PolyRaw.pair hmb (polyEncodeNat hv)) polyKeyVal)
      (PolyRaw.comp (g := fun l : List ℕ => l.length) hs PolyRaw.length)
  have hbit : PolyRaw fun p : α × ℕ =>
      (jb p.1).getD (keyVal (mb p.1) (encodeNat (v p.1)) * (s p.1).length + p.2) false :=
    polyGetDBool (PolyRaw.comp PolyRaw.fst hjb) (polyAdd (PolyRaw.comp PolyRaw.fst hbase)
      PolyRaw.snd)
  have hsym : PolyRaw fun p : α × ℕ => decide ((s p.1).getD p.2 0 = σ p.1) :=
    PolyRaw.comp (PolyRaw.pair (polyGetDNat (PolyRaw.comp PolyRaw.fst hs) PolyRaw.snd)
      (PolyRaw.comp PolyRaw.fst hσ)) PolyRaw.natEq
  have hrange : PolyRaw fun a => List.range (s a).length :=
    PolyRaw.comp (g := fun l : List ℕ => List.range l.length) hs PolyRaw.rangeLength
  exact PolyRaw.boolOp (· && ·) (polyAny hrange hbit)
    (polyAll hrange (PolyRaw.boolOp (fun x y => !x || y) hbit hsym))

theorem polyDpStep {E : α → List (ℕ × ℕ)} {s : α → List ℕ} {mb jb : α → List Bool}
    {st : α → Bool × List Bool} {σ : α → ℕ} (hE : PolyRaw E) (hs : PolyRaw s)
    (hmb : PolyRaw mb) (hjb : PolyRaw jb) (hst : PolyRaw st) (hσ : PolyRaw σ) :
    PolyRaw fun a => dpStep (E a) (allowed (s a) (mb a) (jb a)) (st a) (σ a) := by
  have hedge : PolyRaw fun q : (α × ℕ) × (ℕ × ℕ) =>
      decide (q.2.2 = q.1.2) && (st q.1.1).2.getD q.2.1 false :=
    PolyRaw.boolOp (· && ·)
      (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.snd)
        (PolyRaw.comp PolyRaw.fst PolyRaw.snd)) PolyRaw.natEq)
      (polyGetDBool (PolyRaw.comp (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) hst)
        PolyRaw.snd) (PolyRaw.comp PolyRaw.snd PolyRaw.fst))
  have hv : PolyRaw fun p : α × ℕ =>
      allowed (s p.1) (mb p.1) (jb p.1) p.2 (σ p.1) &&
        ((st p.1).1 || (E p.1).any fun e => decide (e.2 = p.2) && (st p.1).2.getD e.1 false) :=
    PolyRaw.boolOp (· && ·)
      (polyAllowed (PolyRaw.comp PolyRaw.fst hs) (PolyRaw.comp PolyRaw.fst hmb)
        (PolyRaw.comp PolyRaw.fst hjb) PolyRaw.snd (PolyRaw.comp PolyRaw.fst hσ))
      (PolyRaw.boolOp (· || ·) (PolyRaw.comp (PolyRaw.comp PolyRaw.fst hst) PolyRaw.fst)
        (polyAny (PolyRaw.comp PolyRaw.fst hE) hedge))
  exact PolyRaw.pair (PolyRaw.const false)
    (PolyRaw.listMap (PolyRaw.comp (g := fun l : List Bool => List.range l.length)
      (PolyRaw.comp (g := Prod.snd) hst PolyRaw.snd) PolyRaw.rangeLength) hv)


-- The context of the walk search: arcs, query, mask bits and code bits.
abbrev Ctx := List (ℕ × ℕ) × List ℕ × List Bool × List Bool

-- One layer of the walk search, carrying its context along.
def stepC (p : (Ctx × (Bool × List Bool)) × ℕ) : Ctx × (Bool × List Bool) :=
  (p.1.1, dpStep p.1.1.1 (allowed p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2) p.1.2 p.2)

theorem length_encode_stepC (c : Ctx × (Bool × List Bool)) (σ : ℕ) :
    (bitEncode (stepC (c, σ))).length = (bitEncode c).length := by
  obtain ⟨ctx, b, r⟩ := c
  simp only [stepC, dpStep, PolyRaw.encode_pair, List.length_append, length_delimit,
    PolyRaw.encode_bool, length_bitEncode_bits, List.length_map, List.length_range,
    List.length_singleton]

theorem length_encode_foldl_stepC (l : List ℕ) (c : Ctx × (Bool × List Bool)) :
    (bitEncode (l.foldl (fun c a => stepC (c, a)) c)).length = (bitEncode c).length := by
  induction l generalizing c with
  | nil => rfl
  | cons σ l ih => rw [List.foldl_cons, ih, length_encode_stepC]

theorem foldl_stepC (l : List ℕ) (ctx : Ctx) (st : Bool × List Bool) :
    l.foldl (fun c a => stepC (c, a)) (ctx, st) =
      (ctx, l.foldl (dpStep ctx.1 (allowed ctx.2.1 ctx.2.2.1 ctx.2.2.2)) st) := by
  induction l generalizing st with
  | nil => rfl
  | cons σ l ih => rw [List.foldl_cons, List.foldl_cons, ← ih]; rfl

theorem polyStepC : PolyRaw stepC := by
  have h1 : PolyRaw fun p : (Ctx × (Bool × List Bool)) × ℕ => p.1.1 :=
    PolyRaw.comp PolyRaw.fst PolyRaw.fst
  exact PolyRaw.pair h1 (polyDpStep (PolyRaw.comp h1 PolyRaw.fst)
    (PolyRaw.comp (PolyRaw.comp h1 PolyRaw.snd) PolyRaw.fst)
    (PolyRaw.comp (PolyRaw.comp (PolyRaw.comp h1 PolyRaw.snd) PolyRaw.snd) PolyRaw.fst)
    (PolyRaw.comp (PolyRaw.comp (PolyRaw.comp h1 PolyRaw.snd) PolyRaw.snd) PolyRaw.snd)
    (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.snd)

theorem len_fst_le {β γ : Type} [BitstringEncoding β] [BitstringEncoding γ] (x : β) (y : γ) :
    (bitEncode x).length ≤ (bitEncode (x, y)).length := by
  rw [PolyRaw.encode_pair, List.length_append, length_delimit]
  omega

theorem len_snd_le {β γ : Type} [BitstringEncoding β] [BitstringEncoding γ] (x : β) (y : γ) :
    (bitEncode y).length ≤ (bitEncode (x, y)).length := by
  rw [PolyRaw.encode_pair, List.length_append]
  omega

theorem polyFoldC : PolyRaw fun p : (Ctx × (Bool × List Bool)) × List ℕ =>
    p.2.foldl (fun c a => stepC (c, a)) p.1 :=
  PolyRaw.foldl polyStepC Polynomial.X fun c l => by
    rw [length_encode_foldl_stepC, Polynomial.eval_X]
    exact len_fst_le c l

theorem polyDpRun {E : α → List (ℕ × ℕ)} {ℓ : α → List (List ℕ)} {s : α → List ℕ}
    {mb jb : α → List Bool} (hE : PolyRaw E) (hℓ : PolyRaw ℓ) (hs : PolyRaw s)
    (hmb : PolyRaw mb) (hjb : PolyRaw jb) :
    PolyRaw fun a => dpRun (E a) (ℓ a).length (s a) (allowed (s a) (mb a) (jb a)) := by
  have hinit : PolyRaw fun a => (((E a, s a, mb a, jb a) : Ctx),
      (true, (ℓ a).map fun _ => true)) :=
    PolyRaw.pair (PolyRaw.pair hE (PolyRaw.pair hs (PolyRaw.pair hmb hjb)))
      (PolyRaw.pair (PolyRaw.const true) (PolyRaw.listMap (f := fun _ _ => true) hℓ
        (PolyRaw.const true)))
  have hfold := PolyRaw.comp (PolyRaw.pair hinit hs) polyFoldC
  have hany := polyAny (f := fun _ b => b) (PolyRaw.comp (g := fun c : Ctx × (Bool × List Bool) =>
    c.2.2) hfold (PolyRaw.comp PolyRaw.snd PolyRaw.snd)) PolyRaw.snd
  have hempty : PolyRaw fun a => decide ((s a).length = 0) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp (g := fun l : List ℕ => l.length) hs PolyRaw.length)
      (PolyRaw.const 0)) PolyRaw.natEq
  refine (PolyRaw.boolOp (· || ·) hempty hany).congr fun a => ?_
  have he : (s a).isEmpty = decide ((s a).length = 0) := by cases s a <;> rfl
  simp only [dpRun, foldl_stepC, List.map_const', he]
  rfl


-- A decoded instance paired with its padding.
abbrev Inst := CompatibilityInstance ℕ × List Bool

theorem len_list_le (a : Inst) : a.1.2.2.1.length ≤ (bitEncode a).length := by
  obtain ⟨⟨N, E, ℓ, s⟩, pad⟩ := a
  have h1 := PolyRaw.length_le_encode_list ℓ
  have h2 := len_fst_le ℓ s
  have h3 := len_snd_le E (ℓ, s)
  have h4 := len_snd_le N (E, ℓ, s)
  have h5 := len_fst_le (N, E, ℓ, s) pad
  simp only at h1 ⊢
  omega

theorem polyAlg : PolyRaw alg := by
  have hi : PolyRaw fun a : Inst => a.1 := PolyRaw.fst
  have hN : PolyRaw fun a : Inst => a.1.1 := PolyRaw.comp hi PolyRaw.fst
  have hE : PolyRaw fun a : Inst => a.1.2.1 :=
    PolyRaw.comp (PolyRaw.comp hi PolyRaw.snd) PolyRaw.fst
  have hℓ : PolyRaw fun a : Inst => a.1.2.2.1 :=
    PolyRaw.comp (PolyRaw.comp (PolyRaw.comp hi PolyRaw.snd) PolyRaw.snd) PolyRaw.fst
  have hs : PolyRaw fun a : Inst => a.1.2.2.2 :=
    PolyRaw.comp (PolyRaw.comp (PolyRaw.comp hi PolyRaw.snd) PolyRaw.snd) PolyRaw.snd
  have hlen : PolyRaw fun a : Inst => a.1.2.2.1.length :=
    PolyRaw.comp (g := fun l : List (List ℕ) => l.length) hℓ PolyRaw.length
  have hwf : PolyRaw fun a : Inst => wfB a.1 :=
    PolyRaw.boolOp (· && ·) (PolyRaw.comp (PolyRaw.pair hlen hN) PolyRaw.natEq)
      (polyAll hE (PolyRaw.boolOp (· && ·)
        (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.fst)
          (PolyRaw.comp PolyRaw.fst hN)) PolyRaw.natLt)
        (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.snd)
          (PolyRaw.comp PolyRaw.fst hN)) PolyRaw.natLt)))
  have hq : PolyRaw fun q : (Inst × ℕ) × ℕ => q.1.1 := PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have hinner : PolyRaw fun q : (Inst × ℕ) × ℕ =>
      dpRun q.1.1.1.2.1 q.1.1.1.2.2.1.length q.1.1.1.2.2.2
        (allowed q.1.1.1.2.2.2 (encodeNat q.1.2) (encodeNat q.2)) :=
    polyDpRun (PolyRaw.comp (g := fun a : Inst => a.1.2.1) hq hE)
      (PolyRaw.comp (g := fun a : Inst => a.1.2.2.1) hq hℓ)
      (PolyRaw.comp (g := fun a : Inst => a.1.2.2.2) hq hs)
      (polyEncodeNat (PolyRaw.comp PolyRaw.fst PolyRaw.snd)) (polyEncodeNat PolyRaw.snd)
  have hmid : PolyRaw fun p : Inst × ℕ => (List.range p.1.2.length).any fun J =>
      dpRun p.1.1.2.1 p.1.1.2.2.1.length p.1.1.2.2.2
        (allowed p.1.1.2.2.2 (encodeNat p.2) (encodeNat J)) :=
    polyAny (PolyRaw.comp (g := fun l : List Bool => List.range l.length)
      (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.rangeLength) hinner
  have hrange : PolyRaw fun a : Inst => List.range (4 * a.1.2.2.1.length + 4) :=
    PolyRaw.range (polyAdd (polyMul (PolyRaw.const 4) hlen) (PolyRaw.const 4))
      (Polynomial.C 4 * Polynomial.X + Polynomial.C 4) fun a => by
        have := len_list_le a
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        omega
  exact PolyRaw.boolOp (· && ·) hwf (polyAny hrange hmid)

theorem isPolyTime_top : IsPolyTime fun q : List Bool × List Bool =>
    (bitDecode (α := Inst) (delimit q.1 ++ bitEncode q.2)).elim false alg := by
  have hc : PolyCanonical Inst := polyCanonical_prod (polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      polyCanonical_nat)) (polyCanonical_prod (polyCanonical_list (polyCanonical_list
        polyCanonical_nat)) (polyCanonical_list polyCanonical_nat))))
    (polyCanonical_list polyCanonical_bool)
  have hd : PolyDecodable Inst := polyDecodable_prod (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)) (polyDecodable_prod (polyDecodable_list (polyDecodable_list
        polyDecodable_nat)) (polyDecodable_list polyDecodable_nat))))
    (polyDecodable_list polyDecodable_bool)
  have hG := PolyRaw.decodeElim hc hd polyAlg false
  have hU : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hT : IsPolyTime fun x : List Bool =>
      delimit (StreamScan.unframeBits (firstFrame x)) ++ afterFrame x :=
    polyPack (polyFirstFrame.comp hU) polyAfterFrame
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw (hT.comp hG) fun q => ?_
  simp only [Function.comp_apply, PolyRaw.encode_prod, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode]

end Poly

theorem computable_padLen : Computable padLen := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h : Primrec padLen := hpow.comp (Primrec.const 2) (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (hpow.comp (Primrec.const 2) (Primrec.nat_add.comp
      (Primrec.nat_mul.comp Primrec.id Primrec.id) (Primrec.const 2))) Primrec.id)
    (Primrec.const 1))
  exact h.to_comp


open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)

open Classical in
/-- **Compatibility with labels of length one is fixed-parameter tractable** (Theorem 6). There
are a computable function `f : ℕ → ℕ` and a polynomial-time computable function `A`
(`IsPolyTime`) from pairs of bitstrings to booleans such that, for every encoded instance `i`
over `ℕ` with labels of length one and query `s`,
`A (bitEncode i, List.replicate (f |s|) true)` decides whether `i` is compatible. This is the
padded form of fixed-parameter time of `FPTTime` with parameter `|s|`; the explicit running time
`2^{O(|s|)} O(|s|^{|s|+1} |V|² log |V|)` of the color-coding algorithm is not recorded.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 5, Theorem 6. -/
public theorem unitCompatibility_fpt :
    ∃ f : ℕ → ℕ, Computable f ∧ ∃ A : List Bool × List Bool → Bool, IsPolyTime A ∧
      ∀ i : CompatibilityInstance ℕ, HasUnitLabels i →
        A (bitEncode i, List.replicate (f i.2.2.2.length) true) = decide (IsCompatibleInstance i) :=
  ⟨padLen, computable_padLen, _, isPolyTime_top, fun i hu => by
    simp only
    rw [← Cslib.Complexity.PolynomialEncoding.PolyRaw.encode_pair,
      MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
    exact alg_spec i hu⟩

end WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted
