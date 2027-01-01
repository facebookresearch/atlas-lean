/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Deciding the compressed word problem for free groups
-/
module

public import CSLibExt.Computability.Complexity.FreeGroupSLP.Basic
public import CSLibExt.Computability.Complexity.StraightLine.PrefixSuffix
import CSLibExt.Algorithms.Lean.DataStructures.SuffixArray
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import MathlibExt.GroupTheory.FreeGroup.ReducedProduct
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Deciding the compressed word problem for free groups

`isOne p` decides whether a straight-line program `p` over the free group on `ℕ` evaluates to the
identity (`isOne_eq`). Its state holds a straight-line grammar and, for every rule of `p` processed
so far, two rules of this grammar: they describe the reduced words of the value of the rule and of
its inverse, with letters coded by `code`. The states have encodings of polynomial length
(`exists_state_bound`).
-/

@[expose] public section

namespace Cslib.Complexity.FreeGroupSLP

open Cslib.Complexity.StraightLine Cslib.Algorithms.Lean.SuffixArray

/-! ### Coded reduced words -/

/-- **Coding the letters of a free group.** The letter `(a, true)` is coded by `2a` and the
letter `(a, false)` by `2a + 1`. -/
def code (x : ℕ × Bool) : ℕ := 2 * x.1 + cond x.2 0 1

private theorem code_injective : Function.Injective code := by
  rintro ⟨a, s⟩ ⟨b, t⟩ h
  cases s <;> cases t <;> simp [code] at h ⊢ <;> omega

-- The coded reduced word of an element of the free group on `ℕ`.
private def codeOf (g : FreeGroup ℕ) : List ℕ := g.toWord.map code

private theorem length_codeOf (g : FreeGroup ℕ) : (codeOf g).length = g.toWord.length :=
  List.length_map _

private theorem length_toWord_inv (g : FreeGroup ℕ) : g⁻¹.toWord.length = g.toWord.length := by
  simp [FreeGroup.toWord_inv, FreeGroup.invRev]

private theorem lcp_map {β γ : Type*} [DecidableEq β] [DecidableEq γ] {f : β → γ}
    (hf : Function.Injective f) : ∀ l m : List β, lcp (l.map f) (m.map f) = lcp l m
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l, b :: m => by simp only [List.map_cons, lcp, hf.eq_iff, lcp_map hf l m]

-- The coded reduced word of a product, in terms of the number `c` of cancelling letters.
private theorem codeOf_mul (a b : FreeGroup ℕ) {c : ℕ} (hc : lcp a⁻¹.toWord b.toWord = c) :
    codeOf (a * b) = (codeOf a).take (a.toWord.length - c) ++
      (codeOf b).drop ((codeOf b).length - (b.toWord.length - c)) := by
  have h : c ≤ b.toWord.length := hc ▸ lcp_le_right _ _
  have h₁ : a⁻¹.toWord.take c = b.toWord.take c := hc ▸ take_lcp_eq _ _
  have h₂ : ∀ x ∈ a⁻¹.toWord[c]?, x ∉ b.toWord[c]? := fun x hx hy => by
    have : c + 1 ≤ lcp a⁻¹.toWord b.toWord := le_lcp_iff.mpr
      ⟨le_min (List.getElem?_eq_some_iff.mp hx).1 (List.getElem?_eq_some_iff.mp hy).1, by
        rw [List.take_add_one, List.take_add_one, h₁, Option.mem_def.mp hx, Option.mem_def.mp hy]⟩
    omega
  rw [codeOf, FreeGroup.toWord_mul_eq_take_append_drop h₁ h₂, List.map_append, List.map_take,
    List.map_drop, length_codeOf, Nat.sub_sub_self h]
  rfl

/-- The rules of the pair `X` describe the coded reduced words of `g` and of `g⁻¹`. -/
private structure Holds (G : Grammar) (X : ℕ × ℕ) (g : FreeGroup ℕ) : Prop where
  lt_fst : X.1 < G.length
  lt_snd : X.2 < G.length
  eval_fst : eval G X.1 = codeOf g
  eval_snd : eval G X.2 = codeOf g⁻¹

private theorem Holds.mono {G G' : Grammar} (h : G <+: G') {X : ℕ × ℕ} {g : FreeGroup ℕ}
    (hX : Holds G X g) : Holds G' X g :=
  ⟨lt_of_lt_of_le hX.1 h.length_le, lt_of_lt_of_le hX.2 h.length_le,
    by rw [eval_of_isPrefix h hX.1, hX.3], by rw [eval_of_isPrefix h hX.2, hX.4]⟩

private theorem Holds.inv {G : Grammar} {X : ℕ × ℕ} {g : FreeGroup ℕ} (h : Holds G X g) :
    Holds G X.swap g⁻¹ :=
  ⟨h.2, h.1, h.4, by rw [inv_inv]; exact h.3⟩

private theorem holds_zero {G : Grammar} {H : ℕ} (hG : Shape G H) : Holds G (0, 0) 1 :=
  ⟨hG.length_pos, hG.length_pos, hG.eval_zero, by rw [inv_one]; exact hG.eval_zero⟩

/-! ### The longest common prefix by binary search -/

/-- **Comparing prefixes.** For rule indices `a` and `b` in `G`, compare the first `c` letters
of their strings, taking the whole string if it is shorter. Correctness requires the
binary-grammar invariant `Shape G H` for some height bound `H`. -/
def prefixEq (G : Grammar) (a b c : ℕ) : Bool :=
  let p := addCut true G a c
  let q := addCut true p.1 b c
  decide (eval q.1 p.2 = eval q.1 q.2)

/-- One step of the binary search for the length of the longest common prefix, which lies between
the two components of the state. -/
def searchStep (G : Grammar) (a b : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.1 < s.2 then
    if prefixEq G a b ((s.1 + s.2 + 1) / 2) then ((s.1 + s.2 + 1) / 2, s.2)
    else (s.1, (s.1 + s.2 + 1) / 2 - 1)
  else s

/-- **The length of the longest common prefix** of the strings at rule indices `a` and `b` in `G`,
found by binary search. Correctness requires the binary-grammar invariant `Shape G H` for some
height bound `H`. -/
def lcpSearch (G : Grammar) (a b : ℕ) : ℕ :=
  ((searchStep G a b)^[(min ((lens G).getD a 0) ((lens G).getD b 0)).size + 1]
    (0, min ((lens G).getD a 0) ((lens G).getD b 0))).1

private theorem prefixEq_eq {G : Grammar} {H : ℕ} (hG : Shape G H) {a b : ℕ} (ha : a < G.length)
    (hb : b < G.length) (c : ℕ) :
    prefixEq G a b c = decide ((eval G a).take c = (eval G b).take c) := by
  obtain ⟨p₁, p₂, p₃, -, -, p₄⟩ := addCut_spec true hG ha c
  obtain ⟨-, q₂, -, -, -, q₄⟩ :=
    addCut_spec true p₁ (lt_of_lt_of_le hb p₂.isPrefix.length_le) c
  rw [prefixEq, eval_of_isPrefix q₂.isPrefix p₃, p₄, q₄, eval_of_isPrefix p₂.isPrefix hb]
  rfl

private theorem searchStep_spec {G : Grammar} {H : ℕ} (hG : Shape G H) {a b : ℕ}
    (ha : a < G.length) (hb : b < G.length) (s : ℕ × ℕ)
    (h₁ : s.1 ≤ lcp (eval G a) (eval G b)) (h₂ : lcp (eval G a) (eval G b) ≤ s.2)
    (h₃ : s.2 ≤ min (eval G a).length (eval G b).length) :
    (searchStep G a b s).1 ≤ lcp (eval G a) (eval G b) ∧
      lcp (eval G a) (eval G b) ≤ (searchStep G a b s).2 ∧ (searchStep G a b s).2 ≤ s.2 ∧
      (searchStep G a b s).2 - (searchStep G a b s).1 ≤ (s.2 - s.1) / 2 := by
  unfold searchStep
  split_ifs with hlt hp <;> try rw [prefixEq_eq hG ha hb, decide_eq_true_eq] at hp
  · have : (s.1 + s.2 + 1) / 2 ≤ lcp (eval G a) (eval G b) := le_lcp_iff.mpr ⟨by omega, hp⟩
    omega
  · have : ¬(s.1 + s.2 + 1) / 2 ≤ lcp (eval G a) (eval G b) := fun h => hp (take_eq_of_le_lcp h)
    omega
  · omega

private theorem lcpSearch_eq {G : Grammar} {H : ℕ} (hG : Shape G H) {a b : ℕ} (ha : a < G.length)
    (hb : b < G.length) : lcpSearch G a b = lcp (eval G a) (eval G b) := by
  set m := min (eval G a).length (eval G b).length with hm
  set L := lcp (eval G a) (eval G b)
  have key : ∀ k : ℕ, ((searchStep G a b)^[k] (0, m)).1 ≤ L ∧
      L ≤ ((searchStep G a b)^[k] (0, m)).2 ∧ ((searchStep G a b)^[k] (0, m)).2 ≤ m ∧
      ((searchStep G a b)^[k] (0, m)).2 - ((searchStep G a b)^[k] (0, m)).1 ≤ m / 2 ^ k := by
    intro k
    induction k with
    | zero => exact ⟨Nat.zero_le _, le_min (lcp_le_left _ _) (lcp_le_right _ _), le_rfl, by simp⟩
    | succ k ih =>
      obtain ⟨i₁, i₂, i₃, i₄⟩ := ih
      rw [Function.iterate_succ_apply']
      obtain ⟨j₁, j₂, j₃, j₄⟩ := searchStep_spec hG ha hb _ i₁ i₂ i₃
      refine ⟨j₁, j₂, j₃.trans i₃, j₄.trans ?_⟩
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right i₄
  rw [lcpSearch, getD_lens, getD_lens, ← hm]
  obtain ⟨k₁, k₂, -, k₄⟩ := key (m.size + 1)
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le m.lt_size_self (Nat.pow_le_pow_right (by decide)
    (Nat.le_succ _)))] at k₄
  omega

/-! ### Reduced products -/

/-- **The reduced product.** Given a pair `A` of rules for the reduced words of `a` and `a⁻¹` and a
pair `B` for those of `b` and `b⁻¹`, append rules for the reduced words of `a * b` and `(a * b)⁻¹`,
and return the new grammar with the new pair. Correctness requires the binary-grammar invariant
`Shape G H` for some height bound `H`. -/
def mulStep (G : Grammar) (A B : ℕ × ℕ) : Grammar × ℕ × ℕ :=
  let c := lcpSearch G A.2 B.1
  let i := (lens G).getD A.1 0 - c
  let j := (lens G).getD B.1 0 - c
  let p := addJoin G A.1 i B.1 j
  let q := addJoin p.1 B.2 j A.2 i
  (q.1, p.2, q.2)

private theorem mulStep_spec {G : Grammar} {H : ℕ} (hG : Shape G H) {A B : ℕ × ℕ}
    {a b : FreeGroup ℕ} (hA : Holds G A a) (hB : Holds G B b) :
    Shape (mulStep G A B).1 (H + 1) ∧ PairExt G (mulStep G A B).1 ∧
      (mulStep G A B).1.length ≤ G.length + 4 * H + 2 ∧
      Holds (mulStep G A B).1 (mulStep G A B).2 (a * b) := by
  set c := lcp a⁻¹.toWord b.toWord with hc
  have hc₁ : lcpSearch G A.2 B.1 = c := by
    rw [lcpSearch_eq hG hA.2 hB.1, hA.4, hB.3, codeOf, codeOf, lcp_map code_injective]
  have hc₂ : lcp b⁻¹⁻¹.toWord a⁻¹.toWord = c := by rw [inv_inv, lcp_comm]
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := addJoin_spec (hG.mono (Nat.le_succ H)) hA.1 hB.1
    (hG.height_le _ hA.1) (hG.height_le _ hB.1) (a.toWord.length - c) (b.toWord.length - c)
  set p := addJoin G A.1 (a.toWord.length - c) B.1 (b.toWord.length - c)
  obtain ⟨q₁, q₂, q₃, q₄, q₅⟩ := addJoin_spec p₁ (lt_of_lt_of_le hB.2 p₂.isPrefix.length_le)
    (lt_of_lt_of_le hA.2 p₂.isPrefix.length_le)
    ((height_of_isPrefix p₂.isPrefix hB.2).le.trans (hG.height_le _ hB.2))
    ((height_of_isPrefix p₂.isPrefix hA.2).le.trans (hG.height_le _ hA.2))
    (b.toWord.length - c) (a.toWord.length - c)
  set q := addJoin p.1 B.2 (b.toWord.length - c) A.2 (a.toWord.length - c)
  have e : mulStep G A B = (q.1, p.2, q.2) := by
    simp only [mulStep, hc₁, getD_lens, hA.3, hB.3, length_codeOf]
    rfl
  rw [e]
  refine ⟨q₁, p₂.trans q₂, by simp only; omega, lt_of_lt_of_le p₃ q₂.isPrefix.length_le, q₃, ?_, ?_⟩
  · rw [eval_of_isPrefix q₂.isPrefix p₃, p₅, hA.3, hB.3, codeOf_mul a b hc.symm]
  · rw [q₅, eval_of_isPrefix p₂.isPrefix hB.2, eval_of_isPrefix p₂.isPrefix hA.2, hA.4, hB.4,
      mul_inv_rev, codeOf_mul _ _ hc₂, length_toWord_inv, length_toWord_inv]

/-! ### Factors -/

/-- **The rules of a factor.** For a factor of a rule of a program whose earlier rules have the
rule pairs `R`: the pair of the referenced rule (inverted by swapping), or two new letter rules
for a generator. -/
def factorPair (R : List (ℕ × ℕ)) (G : Grammar) (f : Factor) : Grammar × ℕ × ℕ :=
  if f.2.1 then (G, if f.2.2 then back R f.1 (0, 0) else (back R f.1 (0, 0)).swap)
  else (G ++ [[(code (f.1, f.2.2), 1)]] ++ [[(code (f.1, !f.2.2), 1)]], G.length, G.length + 1)

/-- The rule pairs `R` describe the values `vs`. -/
private def Tracks (G : Grammar) (R : List (ℕ × ℕ)) (vs : List (FreeGroup ℕ)) : Prop :=
  R.length = vs.length ∧ ∀ k < R.length, Holds G (R.getD k (0, 0)) (vs.getD k 1)

private theorem Tracks.mono {G G' : Grammar} (h : G <+: G') {R : List (ℕ × ℕ)}
    {vs : List (FreeGroup ℕ)} (hR : Tracks G R vs) : Tracks G' R vs :=
  ⟨hR.1, fun k hk => (hR.2 k hk).mono h⟩

private theorem Tracks.back {G : Grammar} {H : ℕ} (hG : Shape G H) {R : List (ℕ × ℕ)}
    {vs : List (FreeGroup ℕ)} (hR : Tracks G R vs) (x : ℕ) :
    Holds G (back R x (0, 0)) (back vs x 1) := by
  unfold FreeGroupSLP.back
  rw [← hR.1]
  split_ifs
  · by_cases hk : R.length - x < R.length
    · exact hR.2 _ hk
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk),
        List.getD_eq_default _ _ (hR.1 ▸ Nat.le_of_not_lt hk)]
      exact holds_zero hG
  · exact holds_zero hG

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding

/-- The letters of the letter rules of `G` have encodings of length at most `L`. -/
private def LettersLe (G : Grammar) (L : ℕ) : Prop :=
  ∀ b ∈ G, ∀ a, b = [(a, 1)] → (bitEncode a).length ≤ L

private theorem LettersLe.pairExt {G G' : Grammar} {L : ℕ} (h : LettersLe G L) (hG : PairExt G G') :
    LettersLe G' L := by
  obtain ⟨rs, rfl, hrs⟩ := hG
  intro b hb a ha
  rcases List.mem_append.mp hb with hb | hb
  · exact h b hb a ha
  · have := hrs b hb
    simp [ha] at this

private theorem append_letter {G : Grammar} {H L a : ℕ} (hG : Shape G H) (hL : LettersLe G L)
    (ha : (bitEncode a).length ≤ L) :
    Shape (G ++ [[(a, 1)]]) H ∧ LettersLe (G ++ [[(a, 1)]]) L ∧
      eval (G ++ [[(a, 1)]]) G.length = [a] := by
  have hlt : G.length < (G ++ [[(a, 1)]]).length := by simp
  have hrule : (G ++ [[(a, 1)]]).getD G.length [] = [(a, 1)] := by simp
  refine ⟨⟨hG.binary.append fun i hi => ?_, by simp, ?_, fun x hx => ?_⟩, fun b hb a' h => ?_,
    eval_letter _ hlt hrule⟩
  · obtain rfl : i = 0 := by simpa using hi
    exact Or.inr (Or.inl ⟨a, rfl⟩)
  · rw [List.getD_append _ _ _ _ hG.length_pos, hG.rule_zero]
  · by_cases h : x < G.length
    · rw [height_of_isPrefix (List.prefix_append _ _) h]
      exact hG.height_le x h
    · obtain rfl : x = G.length := by simp at hx; omega
      rw [height_letter _ hlt hrule]
      exact Nat.zero_le _
  · rcases List.mem_append.mp hb with hb | hb
    · exact hL b hb a' h
    · have : a = a' := by simpa [List.mem_singleton.mp hb] using h
      exact this ▸ ha

private theorem length_encode_code_le (x : ℕ) (s : Bool) :
    (bitEncode (code (x, s))).length ≤ (bitEncode x).length + 1 := by
  simp only [MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
  apply Nat.size_le.mpr
  have := Nat.lt_size_self x
  have : code (x, s) ≤ 2 * x + 1 := by cases s <;> simp [code]
  rw [pow_succ]
  omega

private theorem factorPair_spec {G : Grammar} {H L : ℕ} (hG : Shape G H) (hL : LettersLe G L)
    {R : List (ℕ × ℕ)} {vs : List (FreeGroup ℕ)} (hR : Tracks G R vs) (f : Factor)
    (hf : (bitEncode f.1).length < L) :
    Shape (factorPair R G f).1 H ∧ G <+: (factorPair R G f).1 ∧ LettersLe (factorPair R G f).1 L ∧
      (factorPair R G f).1.length ≤ G.length + 2 ∧
      Holds (factorPair R G f).1 (factorPair R G f).2 (factorValue vs f) := by
  obtain ⟨x, r, s⟩ := f
  cases r
  · obtain ⟨g₁, g₂, g₃⟩ := append_letter hG hL ((length_encode_code_le x s).trans hf)
    obtain ⟨h₁, h₂, h₃⟩ := append_letter g₁ g₂ ((length_encode_code_le x (!s)).trans hf)
    have e : ∀ t, codeOf (if t then FreeGroup.of x else (FreeGroup.of x)⁻¹) = [code (x, t)] := by
      intro t
      cases t <;> simp [codeOf, FreeGroup.toWord_inv, FreeGroup.toWord_of, FreeGroup.invRev]
    have hf' : factorPair R G (x, false, s) = (G ++ [[(code (x, s), 1)]] ++ [[(code (x, !s), 1)]],
      G.length, G.length + 1) := rfl
    rw [hf']
    refine ⟨h₁, ⟨_, (List.append_assoc _ _ _).symm⟩, h₂, by simp, by simp, by simp, ?_, ?_⟩
    · rw [eval_append_left _ _ (by simp), g₃, ← e s]
      rfl
    · rw [List.length_append, List.length_singleton] at h₃
      rw [h₃, ← e (!s)]
      cases s <;> simp [factorValue]
  · have := hR.back hG x
    refine ⟨hG, List.prefix_refl G, hL, Nat.le_add_right _ _, ?_⟩
    cases s
    · exact this.inv
    · exact this

/-! ### The loop -/

/-- **The events of a program**: one per factor of each rule, then one closing the rule. -/
def events (p : Program) : List (Bool × Factor) :=
  p.flatMap fun r => r.map (fun f => (true, f)) ++ [(false, (0, false, false))]

/-- The state of the loop: the grammar built so far, the rule pairs of the rules already processed,
and the rule pair of the product of the factors already read of the current rule. -/
abbrev State := Grammar × List (ℕ × ℕ) × ℕ × ℕ

/-- **One event of the loop.** A factor multiplies the product by the value of the factor; the end
of a rule stores the pair of the product and starts the next rule. -/
def evStep (st : State) (ev : Bool × Factor) : State :=
  if ev.1 then
    let f := factorPair st.2.1 st.1 ev.2
    let m := mulStep f.1 st.2.2 f.2
    (m.1, st.2.1, m.2)
  else (st.1, st.2.1 ++ [st.2.2], 0, 0)

/-- **The initial state of the loop**: a grammar whose only rule is empty, and an empty product. -/
def initState : State := ([[]], [], 0, 0)

/-- **Deciding the compressed word problem**: whether the rule for the reduced word of the value of
the last rule describes the empty string. -/
def isOne (p : Program) : Bool :=
  let st := (events p).foldl evStep initState
  decide ((lens st.1).getD (back st.2.1 1 (0, 0)).1 0 = 0)

-- The values that the events compute: those of the rules processed, and the current product.
private def evValue (s : List (FreeGroup ℕ) × FreeGroup ℕ) (ev : Bool × Factor) :
    List (FreeGroup ℕ) × FreeGroup ℕ :=
  if ev.1 then (s.1, s.2 * factorValue s.1 ev.2) else (s.1 ++ [s.2], 1)

private theorem foldl_evValue_events (p : Program) :
    (events p).foldl evValue ([], 1) = (values p, 1) := by
  have key : ∀ (vs : List (FreeGroup ℕ)) (r : List Factor) (g : FreeGroup ℕ),
      (r.map fun f => (true, f)).foldl evValue (vs, g) =
        (vs, g * (r.map (factorValue vs)).prod) := by
    intro vs r
    induction r with
    | nil => simp
    | cons f r ih => intro g; simp [evValue, ih, mul_assoc]
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p r ih =>
    have e : events (p ++ [r]) =
        events p ++ (r.map (fun f => (true, f)) ++ [(false, (0, false, false))]) := by
      simp [events]
    rw [e, List.foldl_append, ih, List.foldl_append, key, values_snoc]
    simp [evValue, ruleValue]

/-- The invariant of the loop after `k` events, for factors with encodings of length at most `n`. -/
private structure Inv (n k : ℕ) (st : State) (s : List (FreeGroup ℕ) × FreeGroup ℕ) : Prop where
  shape : Shape st.1 k
  length_le : st.1.length ≤ 1 + k * (4 * k + 6)
  letters : LettersLe st.1 (n + 1)
  pairs : st.2.1.length ≤ k
  tracks : Tracks st.1 st.2.1 s.1
  holds : Holds st.1 st.2.2 s.2

private theorem Inv.evStep {n k : ℕ} {st : State} {s : List (FreeGroup ℕ) × FreeGroup ℕ}
    (h : Inv n k st s) (ev : Bool × Factor) (hev : (bitEncode ev.2.1).length ≤ n) :
    Inv n (k + 1) (evStep st ev) (evValue s ev) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  have e : (k + 1) * (4 * (k + 1) + 6) = k * (4 * k + 6) + 8 * k + 10 := by ring
  obtain ⟨b, f⟩ := ev
  cases b
  · refine ⟨h₁.mono (Nat.le_succ k), ?_, h₃, ?_, ⟨?_, fun i hi => ?_⟩, holds_zero h₁⟩
    · change st.1.length ≤ _
      omega
    · simpa [FreeGroupSLP.evStep] using h₄
    · simpa [FreeGroupSLP.evStep, evValue] using h₅.1
    · change Holds st.1 ((st.2.1 ++ [st.2.2]).getD i (0, 0)) ((s.1 ++ [s.2]).getD i 1)
      by_cases hi' : i < st.2.1.length
      · rw [List.getD_append _ _ _ _ hi', List.getD_append _ _ _ _ (h₅.1 ▸ hi')]
        exact h₅.2 i hi'
      · obtain rfl : i = st.2.1.length := by simp [FreeGroupSLP.evStep] at hi; omega
        rw [List.getD_append_right _ _ _ _ le_rfl, List.getD_append_right _ _ _ _ h₅.1.ge, h₅.1]
        simpa using h₆
  · obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := factorPair_spec h₁ h₃ h₅ f (Nat.lt_succ_of_le hev)
    obtain ⟨m₁, m₂, m₃, m₄⟩ := mulStep_spec f₁ (h₆.mono f₂) f₅
    refine ⟨m₁, ?_, f₃.pairExt m₂, Nat.le_succ_of_le h₄, h₅.mono (f₂.trans m₂.isPrefix), m₄⟩
    change (mulStep (factorPair st.2.1 st.1 f).1 st.2.2 (factorPair st.2.1 st.1 f).2).1.length ≤ _
    omega

private theorem inv_foldl {n : ℕ} : ∀ (evs : List (Bool × Factor)) (k : ℕ) (st : State)
    (s : List (FreeGroup ℕ) × FreeGroup ℕ), Inv n k st s →
      (∀ ev ∈ evs, (bitEncode ev.2.1).length ≤ n) →
      Inv n (k + evs.length) (evs.foldl evStep st) (evs.foldl evValue s)
  | [], _, _, _, h, _ => h
  | ev :: evs, k, st, s, h, hevs => by
    rw [List.length_cons, Nat.add_comm evs.length, ← Nat.add_assoc]
    exact inv_foldl evs (k + 1) _ _ (h.evStep ev (hevs ev (by simp))) fun e he =>
      hevs e (by simp [he])

private theorem inv_initState (n : ℕ) : Inv n 0 initState ([], 1) := by
  have h0 : ∀ i < initState.1.length, i = 0 := fun i hi => by simpa [initState] using hi
  have hG : Shape initState.1 0 := by
    refine ⟨fun i hi => ?_, by simp [initState], rfl, fun i hi => ?_⟩ <;> obtain rfl := h0 i hi
    · exact Or.inl rfl
    · exact le_rfl
  exact ⟨hG, by simp [initState], fun b hb a h => by simp [initState, h] at hb, le_rfl,
    ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, holds_zero hG⟩

private theorem length_encode_factor_le (p : Program) :
    ∀ ev ∈ events p, (bitEncode ev.2.1).length ≤ (bitEncode p).length := by
  intro ev hev
  simp only [events, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_singleton] at hev
  obtain ⟨r, hr, (⟨f, hf, rfl⟩ | rfl)⟩ := hev
  · exact (PolyRaw.length_encode_fst_le f).trans
      ((PolyRaw.length_encode_mem_le hf).trans (PolyRaw.length_encode_mem_le hr))
  · exact Nat.zero_le _

/-- **`isOne` decides whether a program evaluates to the identity.** -/
theorem isOne_eq (p : Program) : isOne p = decide (value p = 1) := by
  have h := inv_foldl (events p) 0 _ _ (inv_initState _) (length_encode_factor_le p)
  rw [foldl_evValue_events] at h
  have hv : back (values p) 1 1 = value p := by
    rcases List.eq_nil_or_concat' (values p) with e | ⟨l, g, e⟩ <;> simp [value, back, e]
  have he := (h.tracks.back h.shape 1).eval_fst
  rw [hv] at he
  simp only [isOne, getD_lens, he, length_codeOf, List.length_eq_zero_iff,
    FreeGroup.toWord_eq_nil_iff]

/-! ### The size of the states -/

private theorem length_events_le (p : Program) : (events p).length ≤ (bitEncode p).length := by
  induction p with
  | nil => exact le_rfl
  | cons r p ih =>
    rw [events, List.flatMap_cons, ← events, PolyRaw.encode_cons]
    have := PolyRaw.length_le_encode_list r
    simp only [List.length_append, List.length_map, List.length_singleton, length_delimit]
    omega

private theorem Inv.length_encode_le {n k W : ℕ} {st : State}
    {s : List (FreeGroup ℕ) × FreeGroup ℕ} (h : Inv n k st s) (hk : k ≤ n)
    (hW : W = n + 2 + n * (4 * n + 6)) :
    (bitEncode st).length ≤ W * (44 * W + 35) + 3 := by
  have hlen : st.1.length ≤ 1 + n * (4 * n + 6) := h.length_le.trans (by gcongr)
  have hnum : ∀ x < st.1.length, (bitEncode x).length ≤ W := fun x hx => by
    have : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self
    rw [MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    omega
  have hG := PolyRaw.length_encode_list_le st.1 (8 * W + 6) fun b hb => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have h₀ : (bitEncode (0 : ℕ)).length = 0 := rfl
    have h₁ : (bitEncode (1 : ℕ)).length = 1 := rfl
    rcases List.getD_eq_getElem st.1 [] hi ▸ h.shape.binary i hi with
      e | ⟨a, e⟩ | ⟨y, z, hy, hz, e⟩
    · simp [e, PolyRaw.encode_nil]
    · have := h.letters _ hb a e
      simp only [e, PolyRaw.encode_cons, PolyRaw.encode_nil, PolyRaw.encode_pair,
        List.length_append, length_delimit, List.append_nil]
      omega
    · have := hnum y (hy.trans hi)
      have := hnum z (hz.trans hi)
      simp only [e, PolyRaw.encode_cons, PolyRaw.encode_nil, PolyRaw.encode_pair,
        List.length_append, length_delimit, List.append_nil]
      omega
  have hR := PolyRaw.length_encode_list_le st.2.1 (3 * W + 1) fun X hX => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hX
    have hX := List.getD_eq_getElem st.2.1 (0, 0) hi ▸ h.tracks.2 i hi
    have := hnum _ hX.lt_fst
    have := hnum _ hX.lt_snd
    rw [PolyRaw.length_encode_prod]
    omega
  have h₁ : st.1.length * (2 * (8 * W + 6) + 1) ≤ W * (2 * (8 * W + 6) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h₂ : st.2.1.length * (2 * (3 * W + 1) + 1) ≤ W * (2 * (3 * W + 1) + 1) :=
    Nat.mul_le_mul_right _ (h.pairs.trans (by omega))
  have h₃ := hnum _ h.holds.lt_fst
  have h₄ := hnum _ h.holds.lt_snd
  have e : W * (44 * W + 35) = 2 * (W * (2 * (8 * W + 6) + 1)) +
      2 * (W * (2 * (3 * W + 1) + 1)) + 3 * W := by ring
  rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod, PolyRaw.length_encode_prod]
  omega

/-- **The states of the loop stay polynomially small.** For a polynomial `q`, the state of the loop
after any number of events of a program `p` has an encoding of length at most `q (|e(p)|)`. -/
theorem exists_state_bound : ∃ q : Polynomial ℕ, ∀ (p : Program) (j : ℕ),
    (bitEncode (((events p).take j).foldl evStep initState)).length ≤
      q.eval (bitEncode p).length := by
  let w : Polynomial ℕ := Polynomial.X + Polynomial.C 2 +
    Polynomial.X * (Polynomial.C 4 * Polynomial.X + Polynomial.C 6)
  refine ⟨w * (Polynomial.C 44 * w + Polynomial.C 35) + Polynomial.C 3, fun p j => ?_⟩
  have h := inv_foldl ((events p).take j) 0 _ _ (inv_initState _) fun ev hev =>
    length_encode_factor_le p ev (List.mem_of_mem_take hev)
  rw [Nat.zero_add] at h
  refine (h.length_encode_le ((List.length_take_le' _ _).trans (length_events_le p)) rfl).trans ?_
  simp [w]

end Cslib.Complexity.FreeGroupSLP
