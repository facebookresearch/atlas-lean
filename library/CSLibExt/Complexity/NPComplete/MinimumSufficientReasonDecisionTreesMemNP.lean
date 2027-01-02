/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumSufficientReasonDecisionTreesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MINIMUM SUFFICIENT REASON for decision trees belongs to NP

The certificate lists the features that a sufficient reason fixes. For each of the two labels, the
verifier reads the preorder token list backwards and keeps a stack with one entry per complete
subtree: whether every leaf that the fixed features leave reachable has that label, and the
features of the subtree. An internal node replaces the two topmost entries by its own. It checks
that its feature occurs in neither of them, even when the node is unreachable, so an accepted tree
is free. Freeness lets us realise either value of an unfixed feature without changing the result
below it.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSufficientReasonDecisionTrees

open StatMech.OSSS
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- For one subtree: whether all its reachable leaves have the label `c`, and its features.
private abbrev Entry := Bool × List ℕ

variable {bs : List Bool} {js : List ℕ} {c : Bool}

/-! ### Trees and their stack entries -/

-- Changing a feature that the tree does not query leaves its value unchanged.
private theorem eval_update {n : ℕ} (t : DecisionTree (Fin n)) (y : Fin n → Bool) (e : Fin n)
    (b : Bool) (h : e ∉ features t) : t.eval (Function.update y e b) = t.eval y := by
  induction t with
  | leaf => rfl
  | node j l r il ir =>
    simp only [features, Finset.mem_insert, Finset.mem_union, not_or] at h
    rw [DecisionTree.eval, DecisionTree.eval, Function.update_of_ne (Ne.symm h.1),
      il h.2.1, ir h.2.2]

-- `y` agrees with the instance `bs` at every feature listed in `js`.
private def Agrees (bs : List Bool) (js : List ℕ) (y : Fin bs.length → Bool) : Prop :=
  ∀ j : Fin bs.length, j.val ∈ js → y j = bs.get j

-- `a` holds the features of `t`, and records whether `t` has the value `c` at every `y` that
-- agrees with `bs` on `js`.
private def Describes (js : List ℕ) (c : Bool) (t : DecisionTree (Fin bs.length)) (a : Entry) :
    Prop :=
  (∀ j, j ∈ features t ↔ j.val ∈ a.2) ∧ (a.1 = true ↔ ∀ y, Agrees bs js y → t.eval y = c)

-- The entry of a node with feature `e` whose subtrees have the entries `a` (value true) and `b`.
private def join (bs : List Bool) (js : List ℕ) (e : ℕ) (a b : Entry) : Entry :=
  (if e ∈ js then if bs.getD e false then a.1 else b.1 else a.1 && b.1, e :: (a.2 ++ b.2))

-- `join` is the entry of a node whose feature is queried in neither subtree.
private theorem describes_node {e : Fin bs.length} {l r : DecisionTree (Fin bs.length)}
    {a b : Entry} (hl : Describes js c l a) (hr : Describes js c r b) (el : e ∉ features l)
    (er : e ∉ features r) : Describes js c (.node e l r) (join bs js e a b) := by
  refine ⟨fun j => by simp [features, join, hl.1, hr.1, Fin.ext_iff], .trans (b := ∀ d,
    (e.val ∈ js → bs.get e = d) → ∀ y, Agrees bs js y → (if d then l.eval y else r.eval y) = c)
    ?_ ⟨fun h y hy => h (y e) (fun he => (hy e he).symm) y hy, fun h d hd y hy => ?_⟩⟩
  · rw [Bool.forall_bool]
    by_cases he : e.val ∈ js <;> cases hb : bs[e.val] <;>
      simp [join, he, hb, hl.2, hr.2, and_comm]
  · have hu : Agrees bs js (Function.update y e d) := by
      intro j hj
      by_cases h : j = e
      · rw [h, Function.update_self, hd (h ▸ hj)]
      · rw [Function.update_of_ne h, hy j hj]
    simpa only [DecisionTree.eval, Function.update_self, eval_update l y e d el,
      eval_update r y e d er] using h _ hu

/-! ### Reading the tokens backwards -/

-- Reads one token in front of the subtrees on the stack. The Boolean of the state records that
-- every token so far was legal: a node needs two subtrees, a feature in range and freeness, and
-- the number of a leaf is 0 or 1.
private def step (c : Bool) (bs : List Bool) (js : List ℕ) (t : Bool × ℕ)
    (s : Bool × List Entry) : Bool × List Entry :=
  let a := s.2.headD (false, [])
  let b := (s.2.drop 1).headD (false, [])
  if t.1 then
    (s.1 && decide (1 < s.2.length) && decide (t.2 < bs.length) && !decide (t.2 ∈ a.2 ++ b.2),
      join bs js t.2 a b :: s.2.drop 2)
  else (s.1 && decide (t.2 < 2), (decide (t.2 = c.toNat), []) :: s.2)

private def run (c : Bool) (bs : List Bool) (js : List ℕ) (ts : List (Bool × ℕ)) :
    Bool × List Entry :=
  ts.foldr (step c bs js) (true, [])

private theorem run_cons (t : Bool × ℕ) (ts : List (Bool × ℕ)) :
    run c bs js (t :: ts) = step c bs js t (run c bs js ts) := rfl

private theorem run_node {e : ℕ} {ts : List (Bool × ℕ)} {a : Entry} {st : List Entry} :
    run c bs js ((true, e) :: ts) = (true, a :: st) ↔ ∃ l r, run c bs js ts = (true, l :: r :: st) ∧
      e < bs.length ∧ e ∉ l.2 ∧ e ∉ r.2 ∧ a = join bs js e l r := by
  rw [run_cons]
  rcases run c bs js ts with ⟨v, _ | ⟨l, _ | ⟨r, s⟩⟩⟩ <;> simp [step, -Prod.exists]
  grind

private theorem run_leaf {j : ℕ} {ts : List (Bool × ℕ)} {a : Entry} {st : List Entry} :
    run c bs js ((false, j) :: ts) = (true, a :: st) ↔
      run c bs js ts = (true, st) ∧ j < 2 ∧ a = (decide (j = c.toNat), []) := by
  rw [run_cons]
  rcases run c bs js ts with ⟨v, s⟩
  simp [step]
  grind

private theorem describes_leaf (b : Bool) :
    Describes (bs := bs) js c (.leaf b) (decide (b.toNat = c.toNat), []) := by
  refine ⟨by simp [features], ?_⟩
  have : ∃ y, Agrees bs js y := ⟨bs.get, fun _ _ => rfl⟩
  cases b <;> cases c <;> simp [DecisionTree.eval, this]

-- If all tokens are legal and the stack is not empty, then the list starts with a free tree that
-- the topmost entry describes.
private theorem parse_of_run (fuel : ℕ) (ts : List (Bool × ℕ)) (a : Entry) (st : List Entry)
    (hf : ts.length ≤ fuel) (h : run c bs js ts = (true, a :: st)) :
    ∃ t rest, parse bs.length fuel ts = some (t, rest) ∧ IsFree t ∧ Describes js c t a ∧
      run c bs js rest = (true, st) ∧ rest.length < ts.length := by
  induction fuel generalizing ts a st with
  | zero => simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp hf), run] at h
  | succ fuel ih =>
    match ts with
    | [] => simp [run] at h
    | (false, j) :: ts =>
      obtain ⟨hr, hj, rfl⟩ := run_leaf.mp h
      interval_cases j
      · exact ⟨_, _, rfl, trivial, describes_leaf false, hr, by simp⟩
      · exact ⟨_, _, rfl, trivial, describes_leaf true, hr, by simp⟩
    | (true, e) :: ts =>
      obtain ⟨a, b, hr, he, ha, hb, rfl⟩ := run_node.mp h
      rw [List.length_cons] at hf
      obtain ⟨l, _, hl, fl, dl, hr, hs⟩ := ih _ _ _ (by omega) hr
      obtain ⟨r, rest, hr, fr, dr, h, hs'⟩ := ih _ _ _ (by omega) hr
      have el := (dl.1 ⟨e, he⟩).not.mpr ha
      have er := (dr.1 ⟨e, he⟩).not.mpr hb
      exact ⟨.node ⟨e, he⟩ l r, rest, by simp [parse, he, hl, hr], ⟨el, er, fl, fr⟩,
        describes_node dl dr el er, h, by rw [List.length_cons]; omega⟩

-- Conversely, a free tree in front of legal tokens pushes one entry that describes it.
private theorem run_of_parse {fuel : ℕ} {ts rest : List (Bool × ℕ)}
    {t : DecisionTree (Fin bs.length)} {st : List Entry}
    (h : parse bs.length fuel ts = some (t, rest)) (hf : IsFree t)
    (hr : run c bs js rest = (true, st)) :
    ∃ a, run c bs js ts = (true, a :: st) ∧ Describes js c t a := by
  induction fuel generalizing ts t rest st with
  | zero => simp [parse] at h
  | succ fuel ih =>
    match ts with
    | [] => simp [parse] at h
    | (false, 0) :: _ | (false, 1) :: _ =>
      cases h
      exact ⟨_, run_leaf.mpr ⟨hr, by decide, rfl⟩, describes_leaf _⟩
    | (false, _ + 2) :: _ => simp [parse] at h
    | (true, e) :: ts =>
      rw [parse] at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      split at h <;> try contradiction
      next he _ _ _ hl _ _ _ hr' =>
        cases h
        obtain ⟨el, er, fl, fr⟩ := hf
        obtain ⟨b, hb, db⟩ := ih hr' fr hr
        obtain ⟨a, ha, da⟩ := ih hl fl hb
        exact ⟨_, run_node.mpr ⟨a, b, ha, he, (da.1 _).not.mp el, (db.1 _).not.mp er, rfl⟩,
          describes_node da db el er⟩

/-! ### The verifier -/

-- The tokens are legal and form one tree, whose reachable leaves all have the label `c`.
private def accepts (c : Bool) (z : MinimumSufficientReasonDecisionTreesInstance × List ℕ) : Bool :=
  let s := run c z.1.2.1 z.2 z.1.1
  s.1 && decide (s.2.map Prod.fst = [true])

private def verify (z : MinimumSufficientReasonDecisionTreesInstance × List ℕ) : Bool :=
  decide (z.2.length ≤ z.1.2.2) && (accepts false z || accepts true z)

private theorem accepts_iff {ts : List (Bool × ℕ)} {k : ℕ} :
    accepts c ((ts, bs, k), js) = true ↔ ∃ t, parse bs.length ts.length ts = some (t, []) ∧
      IsFree t ∧ ∀ y, Agrees bs js y → t.eval y = c := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hv, hs⟩
    obtain ⟨a, ha, h⟩ := List.map_eq_singleton_iff.mp hs
    obtain ⟨t, rest, hp, hf, hd, hr, -⟩ := parse_of_run _ ts a [] le_rfl (Prod.ext hv ha)
    cases rest with
    | nil => exact ⟨t, hp, hf, hd.2.mp h⟩
    | cons x _ => rcases x with ⟨_ | _, _⟩ <;> simp [run_cons, step] at hr
  · rintro ⟨t, hp, hf, hc⟩
    obtain ⟨a, ha, hd⟩ := run_of_parse (js := js) (c := c) hp hf rfl
    simp [ha, hd.2.mpr hc]

private theorem sound (i : MinimumSufficientReasonDecisionTreesInstance) (js : List ℕ)
    (h : verify (i, js) = true) :
    WellFormed i ∧ MinimumSufficientReasonDecisionTreesFeasible i := by
  obtain ⟨ts, bs, k⟩ := i
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨hk, c, h⟩ : js.length ≤ k ∧ ∃ c, accepts c ((ts, bs, k), js) = true :=
    ⟨h.1, h.2.elim (⟨_, ·⟩) (⟨_, ·⟩)⟩
  obtain ⟨t, hp, hf, hc⟩ := accepts_iff.mp h
  have ht : tree (ts, bs, k) = t := by simp [tree, numFeatures, hp]
  refine ⟨⟨by simp [numFeatures, hp], ht.symm ▸ hf⟩,
    Finset.univ.filter fun e => e.val ∈ js, ?_, fun y hy => ?_⟩
  · refine le_trans ?_ ((List.toFinset_card_le js).trans hk)
    exact Finset.card_le_card_of_injOn Fin.val (fun e he => by simpa using he)
      Fin.val_injective.injOn
  · rw [ht]
    exact (hc y fun j hj => hy j (by simpa using hj)).trans (hc _ fun _ _ => rfl).symm

-- For a well-formed yes-instance, the list of the features in a reason within the budget is
-- accepted, and the length of its encoding is at most quadratic in that of the instance.
private theorem complete (i : MinimumSufficientReasonDecisionTreesInstance)
    (h : WellFormed i ∧ MinimumSufficientReasonDecisionTreesFeasible i) :
    ∃ js, verify (i, js) = true ∧ (bitEncode js).length ≤
      (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1) : Polynomial ℕ).eval
        (bitEncode i).length := by
  obtain ⟨ts, bs, k⟩ := i
  obtain ⟨⟨hp, hf⟩, s, hk, hy⟩ := h
  obtain ⟨⟨t, rest⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hp
  have ht : tree (ts, bs, k) = t := by simp_all [tree, numFeatures]
  rw [ht] at hf hy
  have ha : accepts (t.eval bs.get) ((ts, bs, k), s.toList.map Fin.val) = true :=
    accepts_iff.mpr ⟨t, hp, hf, fun y h => hy y fun j hj => h j (by simpa using ⟨j, hj, rfl⟩)⟩
  have hn : bs.length ≤ (bitEncode (ts, bs, k)).length :=
    (PolyRaw.length_le_encode_list bs).trans ((PolyRaw.length_encode_fst_le (bs, k)).trans
      (PolyRaw.length_encode_snd_le (ts, bs, k)))
  refine ⟨s.toList.map Fin.val, ?_, ?_⟩
  · cases hc : t.eval bs.get <;> simp_all [verify]
  · refine (PolyRaw.length_encode_list_le _ (bitEncode (ts, bs, k)).length fun j hj => ?_).trans ?_
    · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hj
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (e.isLt.le.trans hn)
    · have hs : s.card ≤ bs.length := by simpa [numFeatures] using s.card_le_univ
      simpa using hs.trans hn

private theorem polyRaw_accepts (c : Bool) : PolyRaw (accepts c) := by
  -- A step may lengthen the state by at most the space of the entry it reads. A node stores its
  -- feature under two more delimiters, so each token is read in duplicate.
  have h : PolyRaw fun z : MinimumSufficientReasonDecisionTreesInstance × List ℕ =>
      run c z.1.2.1 z.2 z.1.1 := by
    refine (PolyRaw.foldl_delimit (c := fun _ => (true, []))
      (l := fun z => z.1.1.reverse.map fun t => (t, t))
      (f := fun p => step c p.1.1.2.1 p.1.2 p.2.2.1 p.2.1) (by fun_prop) ?_ ?_ ?_).congr fun z => ?_
    · have := PolyRaw.reverse (β := Bool × ℕ)
      fun_prop
    · unfold step join
      fun_prop
    · rintro z ⟨v, _ | ⟨a, _ | ⟨b, s⟩⟩⟩ ⟨⟨_ | _, e⟩, t⟩ <;>
        simp [step, join, PolyRaw.encode_prod, PolyRaw.encode_cons, PolyRaw.encode_append,
          PolyRaw.encode_bool, PolyRaw.encode_nil] <;> omega
    · rw [List.foldl_map, List.foldl_reverse, run]
  unfold accepts
  fun_prop

/-- **MINIMUM SUFFICIENT REASON for decision trees belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumSufficientReasonDecisionTrees_mem_NP :
    minimumSufficientReasonDecisionTreesDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (α := MinimumSufficientReasonDecisionTreesInstance) (β := List ℕ)
    ?_ ?_ (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (P := fun i => WellFormed i ∧ MinimumSufficientReasonDecisionTreesFeasible i) (fun x => ?_)
    (V := verify) ?_ sound _ complete
  · exact polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_bool
      polyCanonical_nat)) (polyCanonical_prod (polyCanonical_list polyCanonical_bool)
      polyCanonical_nat)
  · exact polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_bool
      polyDecodable_nat)) (polyDecodable_prod (polyDecodable_list polyDecodable_bool)
      polyDecodable_nat)
  · cases h : bitDecode (α := MinimumSufficientReasonDecisionTreesInstance) x <;>
      simp [minimumSufficientReasonDecisionTreesDec, h]
  · have h₁ := polyRaw_accepts false
    have h₂ := polyRaw_accepts true
    have := PolyRaw.le (α := MinimumSufficientReasonDecisionTreesInstance × List ℕ)
      (f := fun z => z.2.length) (g := fun z => z.1.2.2) (by fun_prop) (by fun_prop)
    unfold verify
    fun_prop

end MetaMathlibExt.Complexity.NPComplete.MinimumSufficientReasonDecisionTrees
