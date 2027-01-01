/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Weights and lengths of grammar-compressed strings
-/
module

public import CSLibExt.Computability.Complexity.StraightLine.Basic
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weights and lengths of grammar-compressed strings

`weigh w G` adds up, rule by rule, the weights `w s` of the letter symbols of a grammar `G`. When
the weight of `(a, ℓ)` is `ℓ * φ a`, the weight of a rule is the sum of `φ` over the letters of its
string (`getD_weigh`); the lengths `lens G` of the strings are the case `φ = 1`. If all weights are
at most `C`, then the weight of a rule is at most `C * 2 ^ symCount G` (`weigh_le`). Weights and
lengths are computed in polynomial time (`polyRaw_weigh`, `polyRaw_lens`).
-/

@[expose] public section

namespace Cslib.Complexity.StraightLine

open MetaMathlibExt.BitstringEncoding PolynomialEncoding PolynomialEncoding.PolyRaw

/-- **The number of symbols of a grammar.** -/
def symCount (G : Grammar) : ℕ := (G.map List.length).sum

theorem symCount_snoc (G : Grammar) (b : List Sym) :
    symCount (G ++ [b]) = symCount G + b.length := by simp [symCount]

/-- **A grammar has at most as many symbols as its encoding has bits.** -/
theorem symCount_le_encode (G : Grammar) : symCount G ≤ (bitEncode G).length := by
  induction G with
  | nil => simp [symCount]
  | cons b G ih =>
    have h := length_le_encode_list b
    rw [encode_cons, List.length_append, length_delimit]
    simp only [symCount, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem length_le_symCount {G : Grammar} {b : List Sym} (hb : b ∈ G) : b.length ≤ symCount G := by
  induction G with
  | nil => simp at hb
  | cons c G ih =>
    simp only [symCount, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · have := ih hb; omega

/-- **The components of a symbol of a grammar are short**: each has at most as many binary digits
as the encoding of the grammar has bits. -/
theorem size_le_encode {G : Grammar} {b : List Sym} {s : Sym} (hb : b ∈ G) (hs : s ∈ b) :
    s.1.size ≤ (bitEncode G).length ∧ s.2.size ≤ (bitEncode G).length := by
  have h := (length_encode_mem_le hs).trans (length_encode_mem_le hb)
  rw [length_encode_prod] at h
  simp only [MetaMathlibExt.BinaryNatEncoding.length_bitEncode] at h
  omega

/-! ### Weights -/

/-- **The weight of a rule body**, given the weights `ls` of the earlier rules: the sum of `w s`
over its letter symbols `s` and of the weights of the rules its nonterminals name. -/
def weighBody (w : Sym → ℕ) (ls : List ℕ) (b : List Sym) : ℕ :=
  (b.map fun s => if s.2 = 0 then ls.getD s.1 0 else w s).sum

/-- **The weights of the rules of a grammar**, computed rule by rule: a letter symbol `s` counts
`w s`, and a nonterminal the weight of its rule. -/
def weigh (w : Sym → ℕ) (G : Grammar) : List ℕ := ruleRec (weighBody w) G

private theorem weigh_snoc (w : Sym → ℕ) (G : Grammar) (b : List Sym) :
    weigh w (G ++ [b]) = weigh w G ++ [weighBody w (weigh w G) b] :=
  ruleRec_snoc (weighBody w) G b

private theorem length_weigh (w : Sym → ℕ) (G : Grammar) : (weigh w G).length = G.length :=
  length_ruleRec (weighBody w) G

/-- **The weight of a rule is a sum over the letters of its string.** If every letter symbol
`(a, ℓ)` has weight `ℓ * φ a`, then the weight of rule `k` is the sum of `φ a` over the letters `a`
of the string of rule `k`. -/
theorem getD_weigh {w : Sym → ℕ} {φ : ℕ → ℕ} (hw : ∀ s : Sym, s.2 ≠ 0 → w s = s.2 * φ s.1)
    (G : Grammar) (k : ℕ) : (weigh w G).getD k 0 = ((eval G k).map φ).sum := by
  induction G using List.reverseRecOn generalizing k with
  | nil => simp [weigh, eval, evals, ruleRec]
  | append_singleton G b ih =>
    rw [weigh_snoc]
    by_cases hk : k < G.length
    · rw [List.getD_append _ _ _ _ (by rw [length_weigh]; exact hk), eval_append_left _ _ hk]
      exact ih k
    by_cases hk' : k = G.length
    · subst hk'
      rw [eval_snoc_self, List.getD_append_right _ _ _ _ (by rw [length_weigh]), length_weigh,
        Nat.sub_self, List.getD_cons_zero, weighBody, bodyEval, List.map_flatMap]
      rw [List.flatMap_def, List.sum_flatten, List.map_map]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      by_cases h0 : s.2 = 0
      · simp only [h0, ↓reduceIte, Function.comp_apply, symEval]
        rw [getD_evals]
        exact ih s.1
      · simp only [h0, ↓reduceIte, Function.comp_apply, symEval, List.map_replicate,
          List.sum_replicate, smul_eq_mul]
        exact hw s h0
    · rw [List.getD_eq_default _ _ (by simp [length_weigh]; omega),
        eval_of_length_le (by simp; omega)]
      rfl

/-- **Weights grow at most exponentially**: if every symbol of `G` has weight at most `C`, then
every rule of `G` has weight at most `C * 2 ^ symCount G`. -/
theorem weigh_le {w : Sym → ℕ} {C : ℕ} {G : Grammar} (hC : ∀ b ∈ G, ∀ s ∈ b, w s ≤ C) (k : ℕ) :
    (weigh w G).getD k 0 ≤ C * 2 ^ symCount G := by
  induction G using List.reverseRecOn generalizing k with
  | nil => simp [weigh, ruleRec]
  | append_singleton G b ih =>
    have ih' := ih fun b' hb' s hs => hC b' (by simp [hb']) s hs
    rw [weigh_snoc, symCount_snoc, pow_add]
    have h1 : 1 ≤ 2 ^ b.length := Nat.one_le_two_pow
    by_cases hk : k < G.length
    · rw [List.getD_append _ _ _ _ (by rw [length_weigh]; exact hk)]
      calc (weigh w G).getD k 0 ≤ C * 2 ^ symCount G := ih' k
        _ = C * 2 ^ symCount G * 1 := (Nat.mul_one _).symm
        _ ≤ C * 2 ^ symCount G * 2 ^ b.length := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    by_cases hk' : k = G.length
    · subst hk'
      rw [List.getD_append_right _ _ _ _ (by rw [length_weigh]), length_weigh,
        Nat.sub_self, List.getD_cons_zero, weighBody]
      have hsum : ∀ b' : List Sym, (∀ s ∈ b', w s ≤ C) →
          (b'.map fun s => if s.2 = 0 then (weigh w G).getD s.1 0 else w s).sum ≤
            b'.length * (C * 2 ^ symCount G) := by
        intro b' hb'
        induction b' with
        | nil => simp
        | cons s b' ihb =>
          have h₁ := ihb fun t ht => hb' t (by simp [ht])
          have h₂ : (if s.2 = 0 then (weigh w G).getD s.1 0 else w s) ≤ C * 2 ^ symCount G := by
            split_ifs
            · exact ih' s.1
            · exact (hb' s (by simp)).trans (Nat.le_mul_of_pos_right _ (by positivity))
          rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
      calc (b.map fun s => if s.2 = 0 then (weigh w G).getD s.1 0 else w s).sum
          ≤ b.length * (C * 2 ^ symCount G) := hsum b fun s hs => hC b (by simp) s hs
        _ ≤ 2 ^ b.length * (C * 2 ^ symCount G) :=
            Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
        _ = _ := by ring
    · rw [List.getD_eq_default _ _ (by simp [length_weigh]; omega)]
      exact Nat.zero_le _

/-- **The lengths of the strings of the rules of a grammar**, computed rule by rule. -/
def lens (G : Grammar) : List ℕ := weigh (fun s => s.2) G

theorem getD_lens (G : Grammar) (x : ℕ) : (lens G).getD x 0 = (eval G x).length := by
  rw [lens, getD_weigh (φ := fun _ => 1) (fun s _ => (Nat.mul_one s.2).symm)]
  simp

/-- **Strings of rules are at most exponentially long**: if every letter power of `G` has exponent
at most `C`, then every rule of `G` has a string of length at most `C * 2 ^ symCount G`. -/
theorem length_eval_le {C : ℕ} {G : Grammar} (hC : ∀ b ∈ G, ∀ s ∈ b, s.2 ≤ C) (k : ℕ) :
    (eval G k).length ≤ C * 2 ^ symCount G := by
  rw [← getD_lens]
  exact weigh_le hC k

theorem length_eval_le_encode (G : Grammar) (k : ℕ) :
    (eval G k).length ≤ 2 ^ (2 * (bitEncode G).length) := by
  have h := length_eval_le (C := 2 ^ (bitEncode G).length) (G := G)
    (fun b hb s hs => (Nat.size_le.mp (size_le_encode hb hs).2).le) k
  calc (eval G k).length ≤ 2 ^ (bitEncode G).length * 2 ^ symCount G := h
    _ ≤ 2 ^ (bitEncode G).length * 2 ^ (bitEncode G).length :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (symCount_le_encode G))
    _ = _ := by rw [← pow_add, Nat.two_mul]

/-! ### Polynomial time -/

/-- **The weights of the rules are raw polynomial-time.** If the weight `w` is raw polynomial-time
and `w s ≤ 2 ^ (2 |e(s)|)` for every symbol `s`, where `e(s)` is the encoding of `s`, then the map
sending a grammar to the list of the weights of its rules is raw polynomial-time. -/
theorem polyRaw_weigh {w : Sym → ℕ} (hw : PolyRaw w)
    (hb : ∀ s, w s ≤ 2 ^ (2 * (bitEncode s).length)) : PolyRaw (weigh w) := by
  -- One rule.
  have hsym : PolyRaw (fun q : (List ℕ × List Sym) × Sym =>
      if q.2.2 = 0 then q.1.1.getD q.2.1 0 else w q.2) :=
    (ite (eqNat (comp snd snd) (const 0))
      (comp (f := fun q : (List ℕ × List Sym) × Sym => (q.1.1, q.2.1))
        (g := fun p : List ℕ × ℕ => p.1.getD p.2 0)
        (pair (comp fst fst) (comp snd fst)) (getD 0)) (comp snd hw)).congr fun q => by simp
  have hbody : PolyRaw (fun q : List ℕ × List Sym => weighBody w q.1 q.2) :=
    comp (listMap (h := fun q : List ℕ × List Sym => q.2)
      (f := fun q s => if s.2 = 0 then q.1.getD s.1 0 else w s) snd hsym) sum
  have hstep : PolyRaw (fun p : List ℕ × List Sym => p.1 ++ [weighBody w p.1 p.2]) :=
    append fst (singleton hbody)
  refine foldl_of_le (c := fun _ : Grammar => ([] : List ℕ)) (l := fun G => G)
    (f := fun p : List ℕ × List Sym => p.1 ++ [weighBody w p.1 p.2]) (const []) PolyRaw.id hstep
    (Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3)) fun G j => ?_
  -- The weights of a prefix.
  change (bitEncode (weigh w (G.take j))).length ≤ _
  set H := G.take j
  set n := (bitEncode G).length with hn
  have hHn : (bitEncode H).length ≤ n := length_encode_take G j
  have hval : ∀ v ∈ weigh w H, (bitEncode v).length ≤ 3 * n + 1 := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    rw [MetaMathlibExt.BinaryNatEncoding.length_bitEncode, Nat.size_le,
      ← List.getD_eq_getElem _ 0 hk]
    have h₁ := weigh_le (w := w) (C := 2 ^ (2 * n)) (G := H) (fun b hb' s hs =>
      (hb s).trans (Nat.pow_le_pow_right (by omega) (by
        have := (length_encode_mem_le hs).trans (length_encode_mem_le hb')
        omega))) k
    have h₂ := (symCount_le_encode H).trans hHn
    calc (weigh w H).getD k 0 ≤ 2 ^ (2 * n) * 2 ^ symCount H := h₁
      _ ≤ 2 ^ (2 * n) * 2 ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h₂)
      _ = 2 ^ (3 * n) := by rw [← pow_add]; congr 1; omega
      _ < 2 ^ (3 * n + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have h := length_encode_list_le (weigh w H) _ hval
  rw [length_weigh] at h
  have hH : H.length ≤ n := (length_le_encode_list H).trans hHn
  have e : (Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3) : Polynomial ℕ).eval n =
      n * (6 * n + 3) := by simp
  rw [e]
  calc (bitEncode (weigh w H)).length ≤ H.length * (2 * (3 * n + 1) + 1) := h
    _ ≤ n * (2 * (3 * n + 1) + 1) := Nat.mul_le_mul_right _ hH
    _ = n * (6 * n + 3) := by ring

/-- **The lengths of the strings of the rules are raw polynomial-time.** The map sending a grammar
to the list of the lengths of the strings of its rules is raw polynomial-time. -/
theorem polyRaw_lens : PolyRaw lens :=
  polyRaw_weigh (w := fun s => s.2) snd fun s => by
    have h := (Nat.size_le.mp (le_refl s.2.size)).le
    refine h.trans (Nat.pow_le_pow_right (by omega) ?_)
    rw [length_encode_prod]
    simp only [MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    omega

end Cslib.Complexity.StraightLine
