/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Appending prefixes and suffixes in polynomial time
-/
module

public import CSLibExt.Computability.Complexity.StraightLine.PrefixSuffix
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists

/-!
# Appending prefixes and suffixes in polynomial time

Appending to a straight-line grammar the rules for a prefix or a suffix of the string of a rule
(`addCut`), or for a prefix followed by a suffix (`addJoin`), is a raw polynomial-time map.
-/

@[expose] public section

namespace Cslib.Complexity.StraightLine

open MetaMathlibExt.BitstringEncoding PolynomialEncoding PolynomialEncoding.PolyRaw

/-! ### The descent -/

private theorem polyRaw_child (pre : Bool) : PolyRaw (child pre) :=
  comp (f := fun b : List Sym => b.getD (cond pre 0 1) (0, 0)) (g := fun s : Sym => s.1)
    (comp (pair PolyRaw.id (const _)) (getD (0, 0))) fst

private theorem length_encode_child_le (pre : Bool) (G : Grammar) (x : ℕ) :
    (bitEncode (child pre (G.getD x []))).length ≤ (bitEncode G).length + 1 := by
  have h₁ := length_encode_fst_le ((G.getD x []).getD (cond pre 0 1) (0, 0))
  have h₂ := length_encode_getD_le (G.getD x []) (cond pre 0 1) (0, 0)
  have h₃ := length_encode_getD_le G x []
  have h₄ : (bitEncode ((0, 0) : Sym)).length = 1 := rfl
  have h₅ : (bitEncode ([] : List Sym)).length = 0 := rfl
  unfold child
  omega

/-- The input of `addCut`: a grammar, a rule and a length. -/
private abbrev CutIn := Grammar × ℕ × ℕ

private theorem polyRaw_cutStep (pre : Bool) :
    PolyRaw (fun p : CutIn × (ℕ × ℕ × List ℕ) => cutStep pre p.1.1 (lens p.1.1) p.2) := by
  have hG : PolyRaw (fun p : CutIn × (ℕ × ℕ × List ℕ) => p.1.1) := comp fst fst
  have hx : PolyRaw (fun p : CutIn × (ℕ × ℕ × List ℕ) => p.2.1) := comp snd fst
  have hℓ : PolyRaw (fun p : CutIn × (ℕ × ℕ × List ℕ) => p.2.2.1) := comp (comp snd snd) fst
  have hacc : PolyRaw (fun p : CutIn × (ℕ × ℕ × List ℕ) => p.2.2.2) := comp (comp snd snd) snd
  have hbody : PolyRaw (fun p : CutIn × (ℕ × ℕ × List ℕ) => p.1.1.getD p.2.1 []) :=
    comp (pair hG hx) (getD [])
  have ha := comp hbody (polyRaw_child pre)
  have hb := comp hbody (polyRaw_child (!pre))
  have hlens : PolyRaw (fun p : CutIn × (ℕ × ℕ × List ℕ) => lens p.1.1) := comp hG polyRaw_lens
  have hlx := comp (pair hlens hx) (getD 0)
  have hla := comp (pair hlens ha) (getD 0)
  exact (ite (eqNat hℓ (const 0)) snd (ite (le hlx hℓ) (pair hx (pair (const 0) (cons hx hacc)))
    (ite (le hℓ hla) (pair ha (comp snd snd))
      (pair hb (pair (natSub hℓ hla) (cons ha hacc)))))).congr fun p => by
        simp only [cutStep, decide_eq_true_eq]

private theorem iterate_cutStep_le (pre : Bool) (G : Grammar) (x ℓ : ℕ) : ∀ t : ℕ,
    (bitEncode ((cutStep pre G (lens G))^[t] (x, ℓ, [])).1).length ≤
        (bitEncode G).length + (bitEncode x).length + 1 ∧
      ((cutStep pre G (lens G))^[t] (x, ℓ, [])).2.1 ≤ ℓ ∧
      ((cutStep pre G (lens G))^[t] (x, ℓ, [])).2.2.length ≤ t ∧
      ∀ y ∈ ((cutStep pre G (lens G))^[t] (x, ℓ, [])).2.2,
        (bitEncode y).length ≤ (bitEncode G).length + (bitEncode x).length + 1
  | 0 => by simp; omega
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    obtain ⟨h₁, h₂, h₃, h₄⟩ := iterate_cutStep_le pre G x ℓ t
    set s := (cutStep pre G (lens G))^[t] (x, ℓ, [])
    have ha := length_encode_child_le pre G s.1
    have hb := length_encode_child_le (!pre) G s.1
    unfold cutStep
    split_ifs
    · exact ⟨h₁, h₂, by omega, h₄⟩
    · exact ⟨h₁, Nat.zero_le _, Nat.succ_le_succ h₃, List.forall_mem_cons.mpr ⟨h₁, h₄⟩⟩
    · exact ⟨by simp only; omega, h₂, by simp only; omega, h₄⟩
    · exact ⟨by simp only; omega, by simp only; omega, Nat.succ_le_succ h₃,
        List.forall_mem_cons.mpr ⟨by omega, h₄⟩⟩

private theorem polyRaw_cutList (pre : Bool) :
    PolyRaw (fun q : CutIn => cutList pre q.1 q.2.1 q.2.2) := by
  have h := iterate_ctx (c := fun q : CutIn => (q.2.1, q.2.2, ([] : List ℕ))) (l := fun q => q.1)
    (g := fun q => cutStep pre q.1 (lens q.1))
    (pair (comp snd fst) (pair (comp snd snd) (const []))) fst (polyRaw_cutStep pre)
    (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1) + Polynomial.C 4 * Polynomial.X +
      Polynomial.C 2) fun q t ht => ?_
  · exact comp (comp h snd) snd
  · obtain ⟨G, x, ℓ⟩ := q
    obtain ⟨h₁, h₂, h₃, h₄⟩ := iterate_cutStep_le pre G x ℓ t
    simp only at ht ⊢
    set s := (cutStep pre G (lens G))^[t] (x, ℓ, [])
    have h₅ := length_encode_list_le s.2.2 _ h₄
    have h₆ := length_encode_nat_mono h₂
    have h₇ := length_le_encode_list G
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_one]
    rw [length_encode_prod s, length_encode_prod s.2]
    set n := (bitEncode ((G, x, ℓ) : CutIn)).length with hn
    have h₈ : n = 2 * (bitEncode G).length + 1 + (2 * (bitEncode x).length + 1 +
        (bitEncode ℓ).length) := by rw [hn, length_encode_prod, length_encode_prod]
    have h₉ : s.2.2.length * (2 * ((bitEncode G).length + (bitEncode x).length + 1) + 1) ≤
        n * (2 * n + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega

/-! ### Chains -/

private theorem polyRaw_pairBody (pre : Bool) :
    PolyRaw (fun p : ℕ × ℕ => pairBody pre p.1 p.2) := by
  cases pre
  · exact cons (pair snd (const 0)) (singleton (pair fst (const 0)))
  · exact cons (pair fst (const 0)) (singleton (pair snd (const 0)))

private theorem polyRaw_chain (pre : Bool) :
    PolyRaw (fun q : ℕ × List ℕ => chain pre q.1 q.2) := by
  have hidx : PolyRaw (fun p : (ℕ × List ℕ) × ℕ => chainIdx p.1.1 p.1.2 p.2) :=
    (ite (eqNat snd (const 0)) (comp (pair (comp fst snd) (const 0)) (getD 0))
      (natSub (natAdd (comp fst fst) snd) (const 1))).congr fun p => by
        simp [chainIdx, List.headD_eq_head?_getD, List.head?_eq_getElem?,
          List.getD_eq_getElem?_getD]
  have htail : PolyRaw (fun q : ℕ × List ℕ => q.2.tail) := comp snd tail
  exact pair (listMapIdx (f := fun q p => pairBody pre p.1 (chainIdx q.1 q.2 p.2)) htail
    (comp (pair (comp snd fst) (comp (pair fst (comp snd snd)) hidx)) (polyRaw_pairBody pre)))
      (comp (pair PolyRaw.id (comp htail length)) hidx)

/-- **Appending a prefix or a suffix is raw polynomial-time.** For each `pre`, the map sending a
straight-line grammar `G`, a rule `x` and a length `ℓ` to `addCut pre G x ℓ` is raw
polynomial-time. -/
theorem polyRaw_addCut (pre : Bool) :
    PolyRaw (fun q : Grammar × ℕ × ℕ => addCut pre q.1 q.2.1 q.2.2) := by
  have h := comp (pair (comp fst length) (polyRaw_cutList pre)) (polyRaw_chain pre)
  exact pair (append fst (comp h fst)) (comp h snd)

/-- **Appending a prefix followed by a suffix is raw polynomial-time.** The map sending a
straight-line grammar `G`, a rule `x` with a length `i` and a rule `y` with a length `j` to
`addJoin G x i y j` is raw polynomial-time. -/
theorem polyRaw_addJoin :
    PolyRaw (fun q : Grammar × (ℕ × ℕ) × ℕ × ℕ => addJoin q.1 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2) := by
  have hp := comp (f := fun q : Grammar × (ℕ × ℕ) × ℕ × ℕ => (q.1, q.2.1)) (pair fst (comp snd fst))
    (polyRaw_addCut true)
  have hs := comp (pair (comp hp fst) (comp snd snd)) (polyRaw_addCut false)
  exact pair (append (comp hs fst) (singleton (cons (pair (comp hp snd) (const 0))
    (singleton (pair (comp hs snd) (const 0)))))) (comp (comp hs fst) length)

end Cslib.Complexity.StraightLine
