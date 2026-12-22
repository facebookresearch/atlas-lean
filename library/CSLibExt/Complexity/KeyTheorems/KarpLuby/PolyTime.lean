/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Karp-Luby estimator runs in polynomial time
-/
module

public import CSLibExt.Complexity.KeyTheorems.KarpLuby.Estimator
import CSLibExt.Complexity.KeyTheorems.KarpLuby.PolyDecode
import CSLibExt.Complexity.KeyTheorems.KarpLuby.PolyHit
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The Karp-Luby estimator runs in polynomial time

The estimator is computed by two nested folds. The outer fold walks over the terms $C_i$ of
the formula, carrying the remaining random bits, the weighted number of hits found so far, a
unary reserve that pays for the growth of that number, and the prefix $C_0, \dots, C_{i-1}$.
For each term the inner fold draws one block of $m$ random bits per step, at most $2^t$ times,
counting hits in unary and the draws left in binary. Draws past the end of the random bits all
read the empty block, so they are counted at once: the inner fold stops when the random bits
run out (or when $m = 0$) and adds the remaining number of draws if the empty block is a hit.
The inner fold is driven by a copy of the remaining random bits, so it makes at most as many
steps as there are random bits, although $2^t$ need not be polynomial in that number.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.KarpLuby

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
  MetaMathlibExt.BinaryNatEncoding
open PolyTime (of_eq comp2 polyId len_pair len_bits len_append len_cons len_nil fst snd pair)

private abbrev Term := List (ℕ × Bool)
private abbrev DNF := List Term

/-! ### Counting hits among consecutive blocks -/

-- The number of hits of `P` among the first `J` blocks of length `m` of `s`.
private def cnt (P : List Bool → Bool) (m : ℕ) : ℕ → List Bool → ℕ
  | 0, _ => 0
  | J + 1, s => (if P (s.take m) then 1 else 0) + cnt P m J (s.drop m)

private theorem len_filter_range_succ (q : ℕ → Bool) (J : ℕ) :
    ((List.range (J + 1)).filter q).length =
      (if q 0 then 1 else 0) + ((List.range J).filter fun j => q (j + 1)).length := by
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
  by_cases h : q 0 <;>
    simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_map,
      Function.comp_def, Nat.succ_eq_add_one] <;> omega

private theorem filter_eq_cnt (P : List Bool → Bool) (m : ℕ) : ∀ (J : ℕ) (s : List Bool),
    ((List.range J).filter fun j => P ((s.drop (j * m)).take m)).length = cnt P m J s
  | 0, _ => rfl
  | J + 1, s => by
    rw [len_filter_range_succ, cnt, ← filter_eq_cnt P m J (s.drop m)]
    have e : ∀ j, (s.drop ((j + 1) * m)).take m = ((s.drop m).drop (j * m)).take m := by
      intro j
      rw [List.drop_drop, show m + j * m = (j + 1) * m by ring]
    simp only [zero_mul, List.drop_zero, e]

private theorem cnt_const (P : List Bool → Bool) (m : ℕ) (s : List Bool) (h : m = 0 ∨ s = [])
    (J : ℕ) : cnt P m J s = if P [] then J else 0 := by
  have h1 : s.take m = [] := by rcases h with h | h <;> simp [h]
  have h2 : s.drop m = s := by rcases h with h | h <;> simp [h]
  induction J with
  | zero => simp [cnt]
  | succ J ih =>
    rw [cnt, h1, h2, ih]
    split_ifs <;> omega

private theorem hits_eq (m t : ℕ) (φ : DNF) (r : List Bool) (i : ℕ) :
    hits m t φ r i = cnt (hitTerm (φ.take i) (φ.getD i [])) m (2 ^ t) (r.drop (i * 2 ^ t * m)) := by
  have e : ∀ j, (r.drop ((i * 2 ^ t + j) * m)).take m =
      ((r.drop (i * 2 ^ t * m)).drop (j * m)).take m := by
    intro j
    rw [List.drop_drop, show i * 2 ^ t * m + j * m = (i * 2 ^ t + j) * m by ring]
  unfold hits hit block
  simp only [e]
  exact filter_eq_cnt _ _ _ _

/-! ### The inner fold: the draws for one term -/

-- Inner state: remaining random bits `s`, draws left `V`, hits so far in unary `H`, and the
-- context: the variable bitstring `u` (its length is the block length), the term and the
-- prefix of earlier terms.
private abbrev Ctx := List Bool × Term × DNF
private abbrev IState := List Bool × ℕ × List Bool × Ctx

private def drawCond (st : IState) : Bool :=
  (!decide (st.2.1 = 0) && !st.2.2.2.1.isEmpty) && !st.1.isEmpty

private def drawHit (st : IState) : Bool :=
  hitTerm st.2.2.2.2.2 st.2.2.2.2.1 (st.1.take st.2.2.2.1.length)

private def drawStep (st : IState) : IState :=
  if drawCond st then
    (st.1.drop st.2.2.2.1.length, st.2.1 - 1,
      if drawHit st then true :: st.2.2.1 else st.2.2.1, st.2.2.2)
  else st

private def innerLoop (s : List Bool) (T : ℕ) (x : Ctx) : IState :=
  s.foldl (fun st _ => drawStep st) (s, T, [], x)

private theorem poly_drawStep : IsPolyTime drawStep := by
  have pS : IsPolyTime (fun st : IState => st.1) := fst
  have pV : IsPolyTime (fun st : IState => st.2.1) := snd.comp fst
  have pH : IsPolyTime (fun st : IState => st.2.2.1) := (snd.comp snd).comp fst
  have pX : IsPolyTime (fun st : IState => st.2.2.2) := (snd.comp snd).comp snd
  have pU : IsPolyTime (fun st : IState => st.2.2.2.1) := pX.comp fst
  have pC : IsPolyTime (fun st : IState => st.2.2.2.2.1) := (pX.comp snd).comp fst
  have pP : IsPolyTime (fun st : IState => st.2.2.2.2.2) := (pX.comp snd).comp snd
  have hcond : IsPolyTime drawCond :=
    comp2 (comp2 ((pV.comp PolyTime.isZero).comp PolyTime.bnot)
      ((pU.comp PolyTime.isEmpty).comp PolyTime.bnot) PolyTime.band)
      ((pS.comp PolyTime.isEmpty).comp PolyTime.bnot) PolyTime.band
  have hhit : IsPolyTime drawHit :=
    comp2 (pair pP pC) (comp2 pU pS PolyTime.takeU) isPolyTime_hitTerm
  exact PolyTime.ite hcond
    (pair (comp2 pU pS PolyTime.dropU) (pair (pV.comp PolyTime.pred)
      (pair (PolyTime.ite hhit (comp2 (PolyTime.const true) pH PolyTime.cons) pH) pX)))
    polyId

private theorem drawStep_len (st : IState) :
    (bitEncode (drawStep st)).length ≤ (bitEncode st).length + 6 := by
  obtain ⟨s, V, H, x⟩ := st
  have hV := Nat.size_le_size (Nat.sub_le V 1)
  unfold drawStep
  split_ifs
  · simp only [len_pair, len_bits, length_bitEncode, List.length_drop, List.length_cons]
    omega
  · simp only [len_pair, len_bits, length_bitEncode, List.length_drop]
    omega
  · omega

private theorem poly_innerLoop :
    IsPolyTime (fun q : List Bool × ℕ × Ctx => innerLoop q.1 q.2.1 q.2.2) := by
  have hf := PolyTime.foldl (α := Bool) (σ := IState) (fun q => drawStep q.2)
    (snd.comp poly_drawStep) 6 (fun a st => by
      have := drawStep_len st
      dsimp only
      omega)
  have hpre : IsPolyTime (fun q : List Bool × ℕ × Ctx =>
      (q.1, (q.1, q.2.1, ([] : List Bool), q.2.2))) :=
    pair fst (pair fst (pair (snd.comp fst)
      (pair (PolyTime.const []) (snd.comp snd))))
  exact hpre.comp hf

private theorem drawStep_fixed {st : IState} (h : drawCond st = false) (L : ℕ) :
    drawStep^[L] st = st :=
  Function.iterate_fixed (by simp [drawStep, h]) L

private theorem drawStep_stop (s : List Bool) (V : ℕ) (H u : List Bool) (C : Term) (π : DNF)
    (h : drawCond (s, V, H, (u, C, π)) = false) :
    s.drop (V * u.length) = s ∧
      cnt (hitTerm π C) u.length V s = if hitTerm π C [] then V else 0 := by
  rcases V with _ | V
  · simp [cnt]
  cases u with
  | nil => exact ⟨by simp, cnt_const _ _ _ (Or.inl rfl) _⟩
  | cons b u =>
    cases s with
    | nil => exact ⟨by simp, cnt_const _ _ _ (Or.inr rfl) _⟩
    | cons c s => simp [drawCond] at h

private theorem drawStep_iter (u : List Bool) (C : Term) (π : DNF) : ∀ (L : ℕ) (s : List Bool)
    (V : ℕ) (H : List Bool), s.length ≤ L →
    (drawStep^[L] (s, V, H, (u, C, π))).1 = s.drop (V * u.length) ∧
    (drawStep^[L] (s, V, H, (u, C, π))).2.2.1.length +
      (if hitTerm π C [] then (drawStep^[L] (s, V, H, (u, C, π))).2.1 else 0) =
      H.length + cnt (hitTerm π C) u.length V s := by
  intro L
  induction L with
  | zero =>
    intro s V H hs
    have hs' : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hs'
    have hc : drawCond (([] : List Bool), V, H, (u, C, π)) = false := by simp [drawCond]
    obtain ⟨h1, h2⟩ := drawStep_stop [] V H u C π hc
    rw [Function.iterate_zero, id_eq]
    exact ⟨h1.symm, by rw [h2]⟩
  | succ L ih =>
    intro s V H hs
    by_cases hc : drawCond (s, V, H, (u, C, π)) = true
    · have hV : V ≠ 0 := by intro h; simp [drawCond, h] at hc
      have hu : u ≠ [] := by intro h; simp [drawCond, h] at hc
      have hs0 : s ≠ [] := by intro h; simp [drawCond, h] at hc
      obtain ⟨V, rfl⟩ : ∃ V', V = V' + 1 := ⟨V - 1, by omega⟩
      rw [Function.iterate_succ_apply]
      have hstep : drawStep (s, V + 1, H, (u, C, π)) = (s.drop u.length, V,
          if drawHit (s, V + 1, H, (u, C, π)) then true :: H else H, (u, C, π)) := by
        simp only [drawStep, hc, ↓reduceIte, Nat.add_one_sub_one]
      have hh : drawHit (s, V + 1, H, (u, C, π)) = hitTerm π C (s.take u.length) := rfl
      have hlen : (s.drop u.length).length ≤ L := by
        have : 0 < u.length := List.length_pos_iff.2 hu
        have : 0 < s.length := List.length_pos_iff.2 hs0
        rw [List.length_drop]
        omega
      rw [hstep]
      obtain ⟨h1, h2⟩ := ih _ _ _ hlen
      refine ⟨?_, ?_⟩
      · rw [h1, List.drop_drop, show u.length + V * u.length = (V + 1) * u.length by ring]
      · rw [h2, cnt, hh]
        split_ifs <;> (try simp only [List.length_cons]) <;> omega
    · have hc' : drawCond (s, V, H, (u, C, π)) = false := by
        revert hc; cases drawCond (s, V, H, (u, C, π)) <;> simp
      replace hc := hc'
      obtain ⟨h1, h2⟩ := drawStep_stop s V H u C π hc
      rw [drawStep_fixed hc]
      exact ⟨h1.symm, by rw [h2]⟩

private theorem innerLoop_spec (s : List Bool) (T : ℕ) (u : List Bool) (C : Term) (π : DNF) :
    (innerLoop s T (u, C, π)).1 = s.drop (T * u.length) ∧
    (innerLoop s T (u, C, π)).2.2.1.length +
      (if hitTerm π C [] then (innerLoop s T (u, C, π)).2.1 else 0) =
      cnt (hitTerm π C) u.length T s := by
  have h := drawStep_iter u C π s.length s T [] le_rfl
  rw [innerLoop, PolyTime.foldl_iterate]
  simpa using h

/-! ### The outer fold: one step per term -/

-- Outer state: remaining random bits, weighted hits so far `W`, unary reserve, the pair of the
-- variable bitstring and the number of draws per term, and the prefix of processed terms.
private abbrev OState := List Bool × ℕ × List Bool × (List Bool × ℕ) × DNF
-- The inner result together with the outer step's input.
private abbrev Z := IState × Term × OState

private def zOf (q : Term × OState) : Z :=
  (innerLoop q.2.1 q.2.2.2.2.1.2 (q.2.2.2.2.1.1, q.1, q.2.2.2.2.2), q)

private def zHits (z : Z) : ℕ :=
  z.1.2.2.1.length + (if hitTerm z.2.2.2.2.2.2 z.2.1 [] then z.1.2.1 else 0)

private def zX (z : Z) : ℕ :=
  zHits z * 2 ^ (List.replicate (z.2.2.2.2.2.1.1.length - termVars z.2.1) true).length

private def zW' (z : Z) : ℕ := z.2.2.2.1 + zX z

private def zD (z : Z) : List Bool :=
  (List.replicate (zW' z).size true).drop (List.replicate z.2.2.2.1.size true).length

private def zOk (z : Z) : Bool := ((zD z).drop z.2.2.2.2.1.length).isEmpty

private def zFin (z : Z) : OState :=
  (z.1.1, if zOk z then zW' z else z.2.2.2.1,
    if zOk z then z.2.2.2.2.1.drop (zD z).length else z.2.2.2.2.1,
    z.2.2.2.2.2.1, z.2.2.2.2.2.2 ++ [z.2.1])

private def outerStep (q : Term × OState) : OState := zFin (zOf q)

private theorem poly_outerStep : IsPolyTime outerStep := by
  have zI : IsPolyTime (fun z : Z => z.1) := fst
  have zC : IsPolyTime (fun z : Z => z.2.1) := snd.comp fst
  have zW : IsPolyTime (fun z : Z => z.2.2.2.1) :=
    ((snd.comp snd).comp snd).comp fst
  have zR : IsPolyTime (fun z : Z => z.2.2.2.2.1) :=
    (((snd.comp snd).comp snd).comp snd).comp fst
  have zUT : IsPolyTime (fun z : Z => z.2.2.2.2.2.1) :=
    ((((snd.comp snd).comp snd).comp snd).comp snd).comp fst
  have zu : IsPolyTime (fun z : Z => z.2.2.2.2.2.1.1) := zUT.comp fst
  have zP : IsPolyTime (fun z : Z => z.2.2.2.2.2.2) :=
    ((((snd.comp snd).comp snd).comp snd).comp snd).comp snd
  have zIs : IsPolyTime (fun z : Z => z.1.1) := zI.comp fst
  have zIV : IsPolyTime (fun z : Z => z.1.2.1) := (zI.comp snd).comp fst
  have zIH : IsPolyTime (fun z : Z => z.1.2.2.1) :=
    ((zI.comp snd).comp snd).comp fst
  have hHits : IsPolyTime zHits :=
    comp2 (zIH.comp PolyTime.length)
      (PolyTime.ite (comp2 (pair zP zC) (PolyTime.const []) isPolyTime_hitTerm) zIV
        (PolyTime.const 0))
      PolyTime.natAdd
  have hX : IsPolyTime zX := comp2 hHits (comp2 zu zC isPolyTime_freeVarsUnary) PolyTime.shiftUnary
  have hW' : IsPolyTime zW' := comp2 zW hX PolyTime.natAdd
  have hD : IsPolyTime zD :=
    comp2 (zW.comp PolyTime.sizeUnary) (hW'.comp PolyTime.sizeUnary) PolyTime.dropU
  have hOk : IsPolyTime zOk := (comp2 zR hD PolyTime.dropU).comp PolyTime.isEmpty
  have hFin : IsPolyTime zFin :=
    pair zIs (pair (PolyTime.ite hOk hW' zW) (pair
      (PolyTime.ite hOk (comp2 hD zR PolyTime.dropU) zR) (pair zUT (comp2 zP zC PolyTime.snoc))))
  have hpre : IsPolyTime (fun q : Term × OState =>
      (q.2.1, q.2.2.2.2.1.2, (q.2.2.2.2.1.1, q.1, q.2.2.2.2.2))) :=
    pair (snd.comp fst) (pair
      (((((snd.comp snd).comp snd).comp snd).comp fst).comp snd)
      (pair
        (((((snd.comp snd).comp snd).comp snd).comp fst).comp fst)
        (pair fst
          ((((snd.comp snd).comp snd).comp snd).comp snd))))
  have hOf : IsPolyTime zOf := pair (hpre.comp poly_innerLoop) polyId
  exact hOf.comp hFin

private theorem zFin_len (z : Z) (hI : z.1.1.length ≤ z.2.2.1.length) :
    (bitEncode (zFin z)).length ≤
      (bitEncode z.2.2).length + 2 * (bitEncode z.2.1).length + 1 := by
  obtain ⟨I, C, r, W, R, ⟨u, T⟩, π⟩ := z
  have hd : (zD (I, C, r, W, R, (u, T), π)).length =
      (zW' (I, C, r, W, R, (u, T), π)).size - W.size := by
    simp [zD]
  have hok : zOk (I, C, r, W, R, (u, T), π) = true →
      (zD (I, C, r, W, R, (u, T), π)).length ≤ R.length := by
    intro h
    simpa [zOk, List.drop_eq_nil_iff] using h
  dsimp only at hI
  unfold zFin
  dsimp only
  by_cases hk : zOk (I, C, r, W, R, (u, T), π) = true
  · have := hok hk
    simp only [hk, ↓reduceIte, len_pair, len_bits, length_bitEncode, List.length_drop,
      len_append, len_cons, len_nil]
    omega
  · have hk' : zOk (I, C, r, W, R, (u, T), π) = false := by
      revert hk; cases zOk (I, C, r, W, R, (u, T), π) <;> simp
    simp only [hk', Bool.false_eq_true, ↓reduceIte, len_pair, len_bits, length_bitEncode,
      len_append, len_cons, len_nil]
    omega

private theorem outerStep_len (C : Term) (st : OState) :
    (bitEncode (outerStep (C, st))).length ≤
      (bitEncode st).length + 4 * (bitEncode C).length + 1 := by
  obtain ⟨r, W, R, ⟨u, T⟩, π⟩ := st
  have hI := (innerLoop_spec r T u C π).1
  have h := zFin_len (zOf (C, r, W, R, (u, T), π)) (by
    simp only [zOf, hI, List.length_drop]
    omega)
  have e : outerStep (C, r, W, R, (u, T), π) = zFin (zOf (C, r, W, R, (u, T), π)) := rfl
  rw [e]
  simp only [zOf] at h ⊢
  omega

private theorem poly_outerLoop :
    IsPolyTime (fun p : DNF × OState => p.1.foldl (fun s a => outerStep (a, s)) p.2) :=
  PolyTime.foldl (α := Term) (σ := OState) outerStep poly_outerStep 1 outerStep_len

/-! ### Correctness of the outer fold -/

section Outer

variable (u : List Bool) (φ : DNF) (r : List Bool) (n : ℕ)

-- The exponent, the number of draws per term and the size of the reserve.
private def tE : ℕ := sampleExp φ.length n
private def L0 : ℕ := φ.length.size + tE φ n + u.length

private def Wsum (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, hits u.length (tE φ n) φ r j * 2 ^ (u.length - termVars (φ.getD j []))

private def ost (i : ℕ) : OState :=
  (r.drop (i * 2 ^ tE φ n * u.length), Wsum u φ r n i,
    List.replicate (L0 u φ n - (Wsum u φ r n i).size) true, (u, 2 ^ tE φ n), φ.take i)

private theorem Wsum_mono {i : ℕ} (hi : i ≤ φ.length) : Wsum u φ r n i ≤ Wsum u φ r n φ.length :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hi)

private theorem Wsum_lt : Wsum u φ r n φ.length < 2 ^ L0 u φ n := by
  have hle : Wsum u φ r n φ.length ≤ φ.length * (2 ^ tE φ n * 2 ^ u.length) := by
    unfold Wsum
    calc _ ≤ ∑ _j ∈ Finset.range φ.length, 2 ^ tE φ n * 2 ^ u.length := by
          apply Finset.sum_le_sum
          intro j _
          apply Nat.mul_le_mul
          · unfold hits
            exact (List.length_filter_le _ _).trans (by simp)
          · exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      _ = _ := by simp
  have hM := Nat.lt_size_self φ.length
  have hX : 0 < 2 ^ tE φ n * 2 ^ u.length := by positivity
  have : φ.length * (2 ^ tE φ n * 2 ^ u.length) <
      2 ^ φ.length.size * (2 ^ tE φ n * 2 ^ u.length) := Nat.mul_lt_mul_of_pos_right hM hX
  calc _ ≤ _ := hle
    _ < _ := this
    _ = _ := by rw [L0, pow_add, pow_add, mul_assoc]

private theorem step_ost (i : ℕ) (hi : i < φ.length) :
    outerStep (φ[i], ost u φ r n i) = ost u φ r n (i + 1) := by
  have hI := innerLoop_spec (r.drop (i * 2 ^ tE φ n * u.length)) (2 ^ tE φ n) u φ[i] (φ.take i)
  obtain ⟨I, hIeq⟩ : ∃ I, innerLoop (r.drop (i * 2 ^ tE φ n * u.length)) (2 ^ tE φ n)
      (u, φ[i], φ.take i) = I := ⟨_, rfl⟩
  rw [hIeq] at hI
  have hz : zOf (φ[i], ost u φ r n i) = (I, φ[i], r.drop (i * 2 ^ tE φ n * u.length),
      Wsum u φ r n i, List.replicate (L0 u φ n - (Wsum u φ r n i).size) true,
      (u, 2 ^ tE φ n), φ.take i) := by
    rw [← hIeq]
    rfl
  rw [outerStep, hz]
  have hget : φ.getD i [] = φ[i] := by simp [List.getD_eq_getElem?_getD, hi]
  have hhits : zHits (I, φ[i], r.drop (i * 2 ^ tE φ n * u.length),
      Wsum u φ r n i, List.replicate (L0 u φ n - (Wsum u φ r n i).size) true,
      (u, 2 ^ tE φ n), φ.take i) = hits u.length (tE φ n) φ r i := by
    rw [hits_eq, hget, ← hI.2]
    rfl
  have hW' : zW' (I, φ[i], r.drop (i * 2 ^ tE φ n * u.length),
      Wsum u φ r n i, List.replicate (L0 u φ n - (Wsum u φ r n i).size) true,
      (u, 2 ^ tE φ n), φ.take i) = Wsum u φ r n (i + 1) := by
    simp only [zW', zX, hhits, List.length_replicate]
    rw [Wsum, Wsum, Finset.sum_range_succ, hget]
  have hWW : Wsum u φ r n i ≤ Wsum u φ r n (i + 1) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ i))
  have hs1 := Nat.size_le_size hWW
  have hs2 : (Wsum u φ r n (i + 1)).size ≤ L0 u φ n :=
    Nat.size_le.2 (lt_of_le_of_lt (Wsum_mono u φ r n (by omega)) (Wsum_lt u φ r n))
  have hD : zD (I, φ[i], r.drop (i * 2 ^ tE φ n * u.length),
      Wsum u φ r n i, List.replicate (L0 u φ n - (Wsum u φ r n i).size) true,
      (u, 2 ^ tE φ n), φ.take i) =
      List.replicate ((Wsum u φ r n (i + 1)).size - (Wsum u φ r n i).size) true := by
    simp only [zD, hW', List.length_replicate, List.drop_replicate]
  have hOk : zOk (I, φ[i], r.drop (i * 2 ^ tE φ n * u.length),
      Wsum u φ r n i, List.replicate (L0 u φ n - (Wsum u φ r n i).size) true,
      (u, 2 ^ tE φ n), φ.take i) = true := by
    simp only [zOk, hD, List.length_replicate, List.drop_replicate, List.isEmpty_iff,
      List.replicate_eq_nil_iff]
    omega
  have e1 : (r.drop (i * 2 ^ tE φ n * u.length)).drop (2 ^ tE φ n * u.length) =
      r.drop ((i + 1) * 2 ^ tE φ n * u.length) := by
    rw [List.drop_drop, show i * 2 ^ tE φ n * u.length + 2 ^ tE φ n * u.length =
      (i + 1) * 2 ^ tE φ n * u.length by ring]
  have e2 : (List.replicate (L0 u φ n - (Wsum u φ r n i).size) true).drop
      ((Wsum u φ r n (i + 1)).size - (Wsum u φ r n i).size) =
      List.replicate (L0 u φ n - (Wsum u φ r n (i + 1)).size) true := by
    rw [List.drop_replicate, show L0 u φ n - (Wsum u φ r n i).size -
      ((Wsum u φ r n (i + 1)).size - (Wsum u φ r n i).size) =
      L0 u φ n - (Wsum u φ r n (i + 1)).size by omega]
  have e3 : φ.take i ++ [φ[i]] = φ.take (i + 1) := (List.take_succ_eq_append_getElem hi).symm
  simp only [zFin, hOk, ↓reduceIte, hW', hD, List.length_replicate, hI.1, e1, e2, e3, ost]

private theorem outer_fold : ∀ (k i : ℕ), i + k = φ.length →
    (φ.drop i).foldl (fun s a => outerStep (a, s)) (ost u φ r n i) = ost u φ r n φ.length
  | 0, i, h => by
    rw [List.drop_eq_nil_of_le (by omega), List.foldl_nil]
    rw [show i = φ.length by omega]
  | k + 1, i, h => by
    rw [List.drop_eq_getElem_cons (by omega), List.foldl_cons, step_ost u φ r n i (by omega)]
    exact outer_fold k (i + 1) (by omega)

end Outer

/-! ### Assembly -/

private abbrev Q := (List Bool × DNF) × (List Bool × List Bool)

private def eM (q : Q) : ℕ := (List.replicate q.1.2.length true).length
private def eN (q : Q) : ℕ := q.2.2.length
private def etU (q : Q) : List Bool :=
  List.replicate (eN q).size true ++ List.replicate (eN q).size true ++
    List.replicate (eM q).size true ++ [true, true]
private def eT (q : Q) : ℕ := 1 * 2 ^ (etU q).length
private def eR0 (q : Q) : List Bool :=
  List.replicate (eM q).size true ++ etU q ++ List.replicate q.1.1.length true
private def eSt0 (q : Q) : OState := (q.2.1, 0, eR0 q, (q.1.1, eT q), [])
private def eW (q : Q) : ℕ := (q.1.2.foldl (fun s a => outerStep (a, s)) (eSt0 q)).2.1
private def eRes (q : Q) : ℕ := (eW q + 2 ^ ((etU q).length - 1)) / 2 ^ (etU q).length

private theorem poly_eRes : IsPolyTime eRes := by
  have qu : IsPolyTime (fun q : Q => q.1.1) := fst.comp fst
  have qφ : IsPolyTime (fun q : Q => q.1.2) := fst.comp snd
  have qr : IsPolyTime (fun q : Q => q.2.1) := snd.comp fst
  have qw : IsPolyTime (fun q : Q => q.2.2) := snd.comp snd
  have hM : IsPolyTime eM := (qφ.comp PolyTime.lengthU).comp PolyTime.length
  have hN : IsPolyTime eN := qw.comp PolyTime.length
  have htU : IsPolyTime etU :=
    comp2 (comp2 (comp2 (hN.comp PolyTime.sizeUnary) (hN.comp PolyTime.sizeUnary) PolyTime.append)
      (hM.comp PolyTime.sizeUnary) PolyTime.append) (PolyTime.const [true, true]) PolyTime.append
  have hT : IsPolyTime eT := comp2 (PolyTime.const 1) htU PolyTime.shiftUnary
  have hR0 : IsPolyTime eR0 :=
    comp2 (comp2 (hM.comp PolyTime.sizeUnary) htU PolyTime.append) (qu.comp PolyTime.lengthU)
      PolyTime.append
  have hSt0 : IsPolyTime eSt0 :=
    pair qr (pair (PolyTime.const 0) (pair hR0
      (pair (pair qu hT) (PolyTime.const ([] : DNF)))))
  have hW : IsPolyTime eW := (comp2 qφ hSt0 poly_outerLoop).comp (snd.comp fst)
  exact comp2 hW htU PolyTime.roundShiftUnary

private theorem eRes_eq (q : Q) : eRes q = estimate q.1.1.length q.1.2 q.2.2.length q.2.1 := by
  obtain ⟨⟨u, φ⟩, ⟨r, w⟩⟩ := q
  have ht : (etU ((u, φ), (r, w))).length = tE φ w.length := by
    simp only [etU, eN, eM, tE, sampleExp, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]
    omega
  have h0 : eSt0 ((u, φ), (r, w)) = ost u φ r w.length 0 := by
    have hR : eR0 ((u, φ), (r, w)) = List.replicate (L0 u φ w.length) true := by
      simp only [eR0, etU, show ([true, true] : List Bool) = List.replicate 2 true from rfl,
        ← List.replicate_add]
      congr 1
      simp only [eN, eM, L0, tE, sampleExp, List.length_replicate]
      omega
    simp only [eSt0, ost, eT, ht, hR, Wsum, Finset.range_zero, Finset.sum_empty, Nat.size_zero,
      List.take_zero, zero_mul, List.drop_zero, one_mul, Nat.sub_zero]
  have hW : eW ((u, φ), (r, w)) = weightedHits u.length (tE φ w.length) φ r := by
    have := outer_fold u φ r w.length φ.length 0 (by omega)
    rw [List.drop_zero] at this
    unfold eW
    dsimp only
    rw [h0, this]
    rfl
  unfold eRes estimate
  rw [hW, ht]
  rfl

private theorem estimator_eq (z : List Bool × List Bool × List Bool) :
    estimator z = if (decodeInstance z.1).1 then eRes ((decodeInstance z.1).2, z.2) else 0 := by
  unfold estimator decodeInstance
  rcases h : bitDecode (α := List Bool × List (List (ℕ × Bool))) z.1 with _ | ⟨u, φ⟩
  · simp
  · simp [eRes_eq]

/-- **The Karp-Luby estimator runs in polynomial time.** The estimator on encoded inputs
(decode the instance, then compute the Karp-Luby estimate from the random bits and the unary
precision) is polynomial-time computable. -/
public theorem isPolyTime_estimator : IsPolyTime estimator := by
  have h : IsPolyTime (fun z : List Bool × List Bool × List Bool =>
      if (decodeInstance z.1).1 then eRes ((decodeInstance z.1).2, z.2) else 0) :=
    PolyTime.ite ((fst.comp isPolyTime_decodeInstance).comp fst)
      (comp2 ((fst.comp isPolyTime_decodeInstance).comp snd) snd poly_eRes)
      (PolyTime.const 0)
  exact of_eq h fun z => (estimator_eq z).symm

end MetaMathlibExt.Complexity.KeyTheorems.KarpLuby
