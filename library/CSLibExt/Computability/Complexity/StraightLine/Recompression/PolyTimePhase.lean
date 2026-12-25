/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# A phase of recompression in polynomial time
-/
module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
public import CSLibExt.Computability.Complexity.StraightLine.Recompression.Uncross
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.StraightLine.Recompression.Size
import CSLibExt.Computability.Complexity.StraightLine.Weigh
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# A phase of recompression in polynomial time

A phase of recompression is a raw polynomial-time map for schemes given by raw polynomial-time maps
(`polyRaw_phase`).
-/

@[expose] public section

namespace Cslib.Complexity.StraightLine.Recompression

open MetaMathlibExt.BitstringEncoding PolynomialEncoding PolynomialEncoding.PolyRaw

variable {κ : Type} [MetaMathlibExt.BitstringEncoding κ]

/-! ### Joining symbols -/

/-- **Raw polynomial-time joiners**, depending on a parameter: both maps are raw polynomial-time,
and the encoding of a joined symbol is no longer than those of its two parts together. -/
structure PolyJoiner (j : κ → Joiner) : Prop where
  test : PolyRaw (fun q : κ × Sym × Sym => (j q.1).test q.2.1 q.2.2)
  glue : PolyRaw (fun q : κ × Sym × Sym => (j q.1).glue q.2.1 q.2.2)
  short : ∀ k s t, (j k).test s t = true → (bitEncode ((j k).glue s t)).length ≤
    (bitEncode s).length + (bitEncode t).length

private theorem polyRaw_joinAll {j : κ → Joiner} (hj : PolyJoiner j) :
    PolyRaw (fun q : κ × List Sym => joinAll (j q.1) q.2) := by
  have hm : PolyRaw (fun p : (κ × List Sym) × List Sym × Sym => p.2.1) := comp snd fst
  have hs : PolyRaw (fun p : (κ × List Sym) × List Sym × Sym => p.2.2) := comp snd snd
  have ht := comp (pair hm (const 0)) (getD ((0, 0) : Sym))
  have hq := pair (comp (f := fun p : (κ × List Sym) × List Sym × Sym => p.1) fst fst) (pair hs ht)
  have hstep : PolyRaw (fun p : (κ × List Sym) × List Sym × Sym =>
      joinCons (j p.1.1) p.2.2 p.2.1) :=
    (ite (isNil hm) (singleton hs) (ite (comp hq hj.test) (cons (comp hq hj.glue) (comp hm tail))
      (cons hs hm))).congr fun p => by
        rcases p with ⟨a, _ | ⟨t, m⟩, s⟩ <;> rfl
  refine (foldl_delimit (c := fun _ => []) (l := fun q : κ × List Sym => q.2.reverse) (const [])
    (comp snd reverse) hstep fun a m s => ?_).congr fun q => List.foldl_reverse
  rcases m with _ | ⟨t, m⟩
  · simp only [joinCons, encode_cons, encode_nil, List.length_append, length_delimit]
    omega
  · simp only [joinCons_cons]
    split_ifs with h
    · have := hj.short a.1 s t h
      simp only [encode_cons, List.length_append, length_delimit]
      omega
    · rw [encode_cons s, List.length_append, length_delimit]
      omega

private theorem polyRaw_nameSym : PolyRaw nameSym :=
  (ite (eqNat (comp (PolyRaw.id (α := Sym)) snd) (const 0)) PolyRaw.id
    (pair (natPair fst snd) (const 1))).congr fun s => by simp [nameSym]

private theorem polyRaw_compress {j : κ → Joiner} (hj : PolyJoiner j) :
    PolyRaw (fun q : κ × Grammar => compress (j q.1) q.2) :=
  listMap (f := fun q b => (joinAll (j q.1) b).map nameSym) snd
    (listMap (f := fun _ s => nameSym s) (comp (pair (comp fst fst) snd) (polyRaw_joinAll hj))
      (comp snd polyRaw_nameSym))

/-! ### Processing a rule -/

private theorem polyRaw_popFirst {p : κ → ℕ → Bool} (hp : PolyRaw (fun q : κ × ℕ => p q.1 q.2)) :
    PolyRaw (fun q : κ × List Sym => popFirst (p q.1) q.2) := by
  have hs : PolyRaw (fun q : κ × List Sym => q.2.getD 0 (0, 0)) :=
    comp (pair snd (const 0)) (getD (0, 0))
  refine (ite (eqNat (comp hs snd) (const 0)) (pair nil snd) (ite (comp (pair fst (comp hs fst)) hp)
    (pair (singleton hs) (comp snd tail)) (pair nil snd))).congr fun q => ?_
  rcases q with ⟨k, _ | ⟨s, b⟩⟩
  · simp [popFirst]
  · by_cases h : s.2 = 0 <;> cases h' : p k s.1 <;> simp [popFirst, h, h']

private theorem polyRaw_trim {p q : κ → ℕ → Bool} (hp : PolyRaw (fun x : κ × ℕ => p x.1 x.2))
    (hq : PolyRaw (fun x : κ × ℕ => q x.1 x.2)) :
    PolyRaw (fun x : κ × List Sym => trim (p x.1) (q x.1) x.2) := by
  have h₁ := polyRaw_popFirst hp
  have h₂ := comp (pair (fst (α := κ) (β := List Sym)) (comp (comp h₁ snd) reverse))
    (polyRaw_popFirst hq)
  exact pair (comp (comp h₂ snd) reverse) (pair (comp h₁ fst) (comp h₂ fst))

private theorem polyRaw_expandSym : PolyRaw (fun p : List PopData × Sym => expandSym p.1 p.2) := by
  have hx : PolyRaw (fun p : List PopData × Sym => p.1.getD p.2.1 ([], [], [])) :=
    comp (pair fst (comp snd fst)) (getD ([], [], []))
  exact (ite (eqNat (comp snd snd) (const 0)) (ite (lt (comp snd fst) (comp fst length))
    (append (append (comp (comp hx snd) fst) (ite (isNil (comp hx fst)) nil (singleton snd)))
      (comp (comp hx snd) snd)) nil) (singleton snd)).congr fun p => by simp [expandSym]

/-- **Raw polynomial-time schemes**, depending on a parameter. -/
structure PolyScheme (S : κ → Scheme) : Prop where
  pre : PolyJoiner fun k => (S k).pre
  first : PolyRaw (fun q : κ × ℕ => (S q.1).first q.2)
  last : PolyRaw (fun q : κ × ℕ => (S q.1).last q.2)
  join : PolyJoiner fun k => (S k).join

/-- The input of `popRule`: the scheme and the bound `R`, the data of the earlier rules and the
body. -/
private abbrev RuleIn (κ : Type) := (κ × ℕ × Grammar) × List PopData × List Sym

private theorem polyRaw_popRule {S : κ → Scheme} (hS : PolyScheme S) :
    PolyRaw (fun p : RuleIn κ => popRule (S p.1.1) p.1.2.1 p.2.1 p.2.2) := by
  have hk : PolyRaw (fun p : RuleIn κ => p.1.1) := comp fst fst
  have he : PolyRaw (fun p : RuleIn κ => p.2.2.flatMap (expandSym p.2.1)) :=
    listFlatMap (f := fun p s => expandSym p.2.1 s) (comp snd snd)
      (comp (pair (comp (comp fst snd) fst) snd) polyRaw_expandSym)
  have hm := pair hk (comp (pair hk he) (polyRaw_joinAll hS.pre))
  have ht := comp hm (polyRaw_trim (p := fun k => (S k).first) (q := fun k => (S k).last)
    hS.first hS.last)
  exact (ite (lt (comp (comp snd fst) length) (comp (comp fst snd) fst)) ht
    (pair (comp hm snd) (const ([], [])))).congr fun p => by
      simp only [popRule, decide_eq_true_eq]

/-! ### The size of the data -/

/-- The bound on the encodings of the data of the processed rules. -/
private def popBound (n : ℕ) : ℕ := n * (2 * ((6 * n + 3) * (8 * n + 5) + 2) + 1)

private theorem length_encode_popData {S : Scheme} (hS : S.pre.Exact) (R : ℕ) (G : Grammar) :
    (bitEncode (popData S R G)).length ≤ popBound (bitEncode G).length := by
  set n := (bitEncode G).length
  -- The symbols of the data have short encodings.
  have hsym : ∀ x ∈ popData S R G, ∀ s ∈ allSyms x, (bitEncode s).length ≤ 4 * n + 2 := by
    intro x hx s hs
    obtain ⟨b, hb, t, ht, e⟩ := forall_mem_popData (R := R)
      (P := fun s => ∃ b ∈ G, ∃ t ∈ b, s.1 = t.1) (fun s t h hs _ => by rwa [hS.glue_fst h])
      (fun b hb s hs => ⟨b, hb, s, hs, rfl⟩) x hx s hs
    have h₁ := (size_le_encode hb ht).1
    rw [← e] at h₁
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    rw [length_popData] at hk
    have h₂ := snd_le_length_eval hS hk (s := s) (by rwa [List.getD_eq_getElem])
    have h₃ : s.2.size ≤ 2 * n + 1 := by
      rw [Nat.size_le, pow_succ]
      have h₄ : s.2 ≤ 2 ^ (2 * n) := h₂.trans (length_eval_le_encode G k)
      have h₅ : 0 < 2 ^ (2 * n) := Nat.two_pow_pos _
      omega
    rw [length_encode_prod]
    simp only [MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    omega
  -- The data of a rule has few symbols.
  have hx : ∀ x ∈ popData S R G, (bitEncode x).length ≤ (6 * n + 3) * (8 * n + 5) + 2 := by
    intro x hx
    obtain ⟨p₁, p₂, -⟩ := smallEnds_popData S R G x hx
    have p₃ : x.1.length ≤ 3 * n := by
      have h₁ := length_le_symCount (G := popGrammar S R G) (List.mem_map_of_mem hx)
      have h₂ := (counts_popGrammar hS.toProper R G).1
      have h₃ := ntCount_le_symCount G
      have h₄ := symCount_le_encode G
      omega
    have hl : ∀ (l : List Sym) (N : ℕ), (∀ s ∈ l, s ∈ allSyms x) → l.length ≤ N →
        (bitEncode l).length ≤ N * (8 * n + 5) := fun l N hl hN =>
      (length_encode_list_le l (4 * n + 2) fun s hs => hsym x hx s (hl s hs)).trans
        (Nat.mul_le_mul hN (by omega))
    have b₁ := hl x.1 _ (fun s hs => List.mem_append_left _ (List.mem_append_right _ hs)) p₃
    have b₂ := hl x.2.1 _ (fun s hs => List.mem_append_left _ (List.mem_append_left _ hs)) p₁
    have b₃ := hl x.2.2 _ (fun s hs => List.mem_append_right _ hs) p₂
    have e : (6 * n + 3) * (8 * n + 5) = 2 * (3 * n * (8 * n + 5)) + 3 * (8 * n + 5) := by ring
    rw [length_encode_prod, length_encode_prod x.2]
    omega
  have h := length_encode_list_le (popData S R G) _ hx
  rw [length_popData] at h
  exact h.trans (Nat.mul_le_mul_right _ (length_le_encode_list G))

private theorem polyRaw_popData {S : κ → Scheme} (hS : PolyScheme S)
    (hS' : ∀ k, (S k).pre.Exact) :
    PolyRaw (fun q : κ × ℕ × Grammar => popData (S q.1) q.2.1 q.2.2) := by
  refine foldl_ctx (c := fun _ => []) (l := fun q : κ × ℕ × Grammar => q.2.2)
    (f := fun p : RuleIn κ => p.2.1 ++ [popRule (S p.1.1) p.1.2.1 p.2.1 p.2.2]) (const [])
    (comp snd snd) (append (comp snd fst) (singleton (polyRaw_popRule hS)))
    (Polynomial.X * (Polynomial.C 2 * ((Polynomial.C 6 * Polynomial.X + Polynomial.C 3) *
      (Polynomial.C 8 * Polynomial.X + Polynomial.C 5) + Polynomial.C 2) + 1)) fun q j => ?_
  have h₁ := length_encode_popData (hS' q.1) q.2.1 (q.2.2.take j)
  have h₂ : (bitEncode (q.2.2.take j)).length ≤ (bitEncode q).length :=
    (length_encode_take q.2.2 j).trans
      ((length_encode_snd_le q.2).trans (length_encode_snd_le q))
  have h₃ : popBound (bitEncode (q.2.2.take j)).length ≤ popBound (bitEncode q).length := by
    unfold popBound
    gcongr
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_one]
  exact h₁.trans h₃

/-- **A phase of recompression is raw polynomial-time**, for a raw polynomial-time scheme whose
first joiner keeps strings. -/
theorem polyRaw_phase {S : κ → Scheme} (hS : PolyScheme S) (hS' : ∀ k, (S k).pre.Exact) :
    PolyRaw (fun q : κ × ℕ × Grammar => phase (S q.1) q.2.1 q.2.2) :=
  comp (pair (fst (α := κ) (β := ℕ × Grammar))
    (listMap (f := fun _ (x : PopData) => x.1) (polyRaw_popData hS hS') (comp snd fst)))
    (polyRaw_compress hS.join)

end Cslib.Complexity.StraightLine.Recompression
