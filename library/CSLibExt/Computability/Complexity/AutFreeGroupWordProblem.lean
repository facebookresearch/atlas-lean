/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Polynomial-time word problem for `Aut(Fₙ)` (Kourovka Notebook Problem 16.109)

For each rank `n ≥ 2`, a polynomial-time algorithm decides whether a word in any fixed finite
generating family of `Aut(Fₙ)` represents the identity.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.FreeGroupSLP.WordProblem
import CSLibExt.Computability.Complexity.PolyTime.Fold
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.GroupTheory.AutFreeGroupWordProblemPolyTimeKourovka16Problem109Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems,
Problem 16.109 (not read; unverified) (V. E.
Shpilrain). UnsolvedMath record UM-00701300 (`KOU-16.109`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Polynomial time is the repository's bitstring complexity class `P`
(`MetaMathlibExt.ComplexityTheory`). A word over a finite generating family `gens : Fin k → Aut(Fₙ)`
is a list of letters `(i, b)`, `i : ℕ`, in the repository's bitstring encoding; the language accepts
the words whose letter indices are below `k` and which spell the identity. The target is stated for
every finite generating family: Schleimer notes (Remark 5.1) that a different generating set changes
running times by at most a multiplicative constant, so "some particular finite presentation" and
"every finite generating set" are equivalent.
-/

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding

/-- **The automorphism spelled by a word.** Let $F_n$ be the free group on $n$ generators and let
$g_0, \dots, g_{k-1}$ be automorphisms of $F_n$. A word $w = ((i_1, b_1), \dots, (i_r, b_r))$ is a
finite list of letters $(i, b)$ with $i \in \mathbb{N}$ and $b$ a boolean. The automorphism
spelled by $w$ over $(g_i)$ is the product $a_1 a_2 \cdots a_r$ in $\operatorname{Aut}(F_n)$,
whose group operation is composition, where for $i_j < k$ the factor $a_j$ is $g_{i_j}$ if $b_j$ is
true and $g_{i_j}^{-1}$ if $b_j$ is false, and for $i_j \ge k$ the factor $a_j$ is the identity.
The empty word spells the identity. -/
def evalAutWord {n k : ℕ} (gens : Fin k → MulAut (FreeGroup (Fin n))) (w : List (ℕ × Bool)) :
    MulAut (FreeGroup (Fin n)) :=
  FreeGroup.lift (fun i : ℕ => if h : i < k then gens ⟨i, h⟩ else 1) (FreeGroup.mk w)

open Classical in
/-- **The word problem of Aut(Fₙ) for a family of automorphisms.** Let $F_n$ be the free group on
$n$ generators and let $g_0, \dots, g_{k-1}$ be automorphisms of $F_n$. A word is a finite list of
letters $(i, b)$ with $i \in \mathbb{N}$ and $b$ a boolean. The word problem for $(g_i)$ is the
decision problem that accepts a bitstring $x$ exactly when $x$ decodes, under the canonical
bitstring encoding of lists of pairs of a natural number and a boolean, to a word $w$ such that
every letter $(i, b)$ of $w$ has $i < k$ and the automorphism spelled by $w$ over $(g_i)$ is the
identity; here the letter $(i, \mathrm{true})$ stands for $g_i$ and $(i, \mathrm{false})$ for
$g_i^{-1}$. Bitstrings that do not decode to a word are rejected. -/
noncomputable def autWordProblem {n k : ℕ} (gens : Fin k → MulAut (FreeGroup (Fin n))) :
    DecisionProblem := fun x =>
  match bitDecode (α := List (ℕ × Bool)) x with
  | some w => decide ((∀ l ∈ w, l.1 < k) ∧ evalAutWord gens w = 1)
  | none => false

/-- **Polynomial-time word problem for Aut(Fₙ) (Kourovka 16.109).** The proposition that for
every $n \ge 2$, writing $F_n$ for the free group on $n$ generators, for every natural number $k$
and every family $g_0, \dots, g_{k-1}$ of automorphisms of $F_n$ that generates
$\operatorname{Aut}(F_n)$, the word problem of $\operatorname{Aut}(F_n)$ for the family
$(g_i)$, a decision problem on bitstrings, belongs to the complexity class P. -/
def autFreeGroupWordProblemInP : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (k : ℕ) (gens : Fin k → MulAut (FreeGroup (Fin n))),
    Subgroup.closure (Set.range gens) = ⊤ → autWordProblem gens ∈ P

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.FreeGroupSLP

/-! ### The images of the generators as straight-line programs -/

section Images

variable {n k : ℕ} (gens : Fin k → MulAut (FreeGroup (Fin n)))

-- The automorphism a letter stands for: `gᵢ` or `gᵢ⁻¹` for `i < k`, the identity otherwise.
private def letterAut (l : ℕ × Bool) : MulAut (FreeGroup (Fin n)) :=
  if h : l.1 < k then (if l.2 then gens ⟨l.1, h⟩ else (gens ⟨l.1, h⟩)⁻¹) else 1

private theorem letterAut_of_le {i : ℕ} (hi : k ≤ i) (b : Bool) : letterAut gens (i, b) = 1 := by
  simp [letterAut, Nat.not_lt.mpr hi]

private theorem evalAutWord_eq_prod (w : List (ℕ × Bool)) :
    evalAutWord gens w = (w.map (letterAut gens)).prod := by
  rw [evalAutWord, FreeGroup.lift_mk]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  obtain ⟨i, b⟩ := l
  by_cases h : i < k <;> cases b <;> simp [letterAut, h]

-- A homomorphism out of a free group sends a word to the product of the images of its letters.
private theorem hom_mk {α G : Type} [Group G] (h : FreeGroup α →* G) (L : List (α × Bool)) :
    h (FreeGroup.mk L) =
      (L.map fun x => cond x.2 (h (FreeGroup.of x.1)) (h (FreeGroup.of x.1))⁻¹).prod := by
  have e : h = FreeGroup.lift (fun a => h (FreeGroup.of a)) :=
    FreeGroup.ext_hom _ _ fun a => by simp
  conv_lhs => rw [e]
  exact FreeGroup.lift_mk

-- The rule for the generator `m` in the block of rules of an automorphism `a`: the image of `m`
-- under `a`, read off the previous block, which sits `n` rules earlier.
private def imageRule (a : MulAut (FreeGroup (Fin n))) (m : ℕ) : List Factor :=
  if h : m < n then
    (a (FreeGroup.of ⟨m, h⟩)).toWord.map fun x => (n + m - x.1.val, true, x.2)
  else []

-- The block of rules of an automorphism: one rule per generator.
private def imageBlock (a : MulAut (FreeGroup (Fin n))) : Program :=
  (List.range n).map (imageRule a)

-- The first block: the generators themselves.
private def startBlock (n : ℕ) : Program :=
  (List.range n).map fun m => [(m, false, true)]

-- The program for the word `w` and the generator `m`: its value is `ψ(xₘ) xₘ⁻¹`, where `ψ` is the
-- automorphism spelled by `w`.
private def imageProgram (w : List (ℕ × Bool)) (m : ℕ) : Program :=
  startBlock n ++ w.flatMap (fun l => imageBlock (letterAut gens l)) ++
    [[(n - m, true, true), (m, false, false)]]

private theorem values_startBlock (n : ℕ) :
    values (startBlock n) = (List.range n).map fun m => FreeGroup.of m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [startBlock, List.range_succ, List.map_append, List.map_singleton, ← startBlock, values_snoc,
      ih]
    simp [ruleValue, factorValue]

-- One block of rules appends the images of the generators under `φ * a`, given the images
-- under `φ` in the last `n` values.
private theorem foldl_imageBlock (a φ : MulAut (FreeGroup (Fin n))) (vs : List (FreeGroup ℕ))
    (hlen : n ≤ vs.length)
    (hvs : ∀ j : Fin n, vs.getD (vs.length - n + j) 1 =
      FreeGroup.map Fin.val (φ (FreeGroup.of j))) :
    (imageBlock a).foldl (fun vs r => vs ++ [ruleValue vs r]) vs =
      vs ++ (List.range n).map fun m =>
        if h : m < n then FreeGroup.map Fin.val ((φ * a) (FreeGroup.of ⟨m, h⟩)) else 1 := by
  suffices key : ∀ c ≤ n, ((List.range c).map (imageRule a)).foldl
      (fun vs r => vs ++ [ruleValue vs r]) vs =
      vs ++ (List.range c).map fun m =>
        if h : m < n then FreeGroup.map Fin.val ((φ * a) (FreeGroup.of ⟨m, h⟩)) else 1 from
    key n le_rfl
  intro c hc
  induction c with
  | zero => simp
  | succ c ih =>
    have hcn : c < n := by omega
    set g := fun m => if h : m < n then FreeGroup.map Fin.val ((φ * a) (FreeGroup.of ⟨m, h⟩))
      else 1 with hg
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, ih (by omega),
      List.map_append, List.map_singleton, List.foldl_cons, List.foldl_nil, List.append_assoc]
    suffices hr : ruleValue (vs ++ (List.range c).map g) (imageRule a c) = g c by rw [hr]
    have key := hom_mk ((FreeGroup.map Fin.val).comp φ.toMonoidHom)
      (a (FreeGroup.of ⟨c, hcn⟩)).toWord
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, FreeGroup.mk_toWord] at key
    have hgc : g c = FreeGroup.map Fin.val (φ (a (FreeGroup.of ⟨c, hcn⟩))) := by
      simp only [hg, hcn, dite_true, MulAut.mul_apply]
    rw [hgc, key, ruleValue, imageRule, dite_eq_left_of_eq_true (eq_true hcn), List.map_map]
    congr 1
    refine List.map_congr_left ?_
    rintro ⟨j, s⟩ _
    have hx : (j : ℕ) < n := j.isLt
    have hL : (vs ++ (List.range c).map g).length = vs.length + c := by simp
    have hle : n + c - (j : ℕ) ≤ (vs ++ (List.range c).map g).length := by rw [hL]; omega
    have hidx : (vs ++ (List.range c).map g).length - (n + c - (j : ℕ)) = vs.length - n + j := by
      rw [hL]; omega
    have hget : (vs ++ (List.range c).map g).getD (vs.length - n + j) 1 =
        FreeGroup.map Fin.val (φ (FreeGroup.of j)) := by
      rw [List.getD_append _ _ _ _ (by omega)]
      exact hvs j
    simp only [Function.comp_apply, factorValue, back, hle, ↓reduceIte, hidx, hget]
    cases s <;> rfl

private theorem values_images (w : List (ℕ × Bool)) :
    (values (startBlock n ++ w.flatMap (fun l => imageBlock (letterAut gens l)))).length =
        n * (w.length + 1) ∧
      ∀ j : Fin n,
        (values (startBlock n ++ w.flatMap (fun l => imageBlock (letterAut gens l)))).getD
          (n * w.length + j) 1 =
          FreeGroup.map Fin.val ((w.map (letterAut gens)).prod (FreeGroup.of j)) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [List.flatMap_nil, List.append_nil, values_startBlock, List.length_map,
      List.length_range, List.length_nil, zero_add, mul_one, mul_zero, List.map_nil,
      List.prod_nil, MulAut.one_apply, true_and]
    intro j
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  | append_singleton w l ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    set vs := values (startBlock n ++ w.flatMap (fun l => imageBlock (letterAut gens l)))
    have hn : n ≤ vs.length := by rw [ih₁]; exact Nat.le_mul_of_pos_right n (Nat.succ_pos _)
    have hvs : ∀ j : Fin n, vs.getD (vs.length - n + j) 1 =
        FreeGroup.map Fin.val ((w.map (letterAut gens)).prod (FreeGroup.of j)) := by
      intro j
      rw [← ih₂ j, ih₁, Nat.mul_succ, Nat.add_sub_cancel]
    rw [List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, values_append,
      foldl_imageBlock (letterAut gens l) _ vs hn hvs]
    constructor
    · simp only [List.length_append, List.length_map, List.length_range, ih₁,
        List.length_singleton]
      ring
    · intro j
      have hj := j.isLt
      rw [List.length_append, List.length_singleton,
        List.getD_append_right _ _ _ _ (by rw [ih₁]; omega), ih₁,
        show n * (w.length + 1) + ↑j - n * (w.length + 1) = ↑j by omega,
        List.getD_eq_getElem _ _ (by simp [hj])]
      simp [hj, List.map_append, List.prod_append]

private theorem value_imageProgram (w : List (ℕ × Bool)) (m : Fin n) :
    value (imageProgram gens w m) =
      FreeGroup.map Fin.val (evalAutWord gens w (FreeGroup.of m)) * (FreeGroup.of (m : ℕ))⁻¹ := by
  obtain ⟨h₁, h₂⟩ := values_images gens w
  rw [imageProgram, value_snoc, ruleValue]
  have hm := m.isLt
  have hpos : n ≤ n * (w.length + 1) := Nat.le_mul_of_pos_right n (Nat.succ_pos _)
  have hle : n - ↑m ≤
      (values (startBlock n ++ w.flatMap (fun l => imageBlock (letterAut gens l)))).length := by
    rw [h₁]; omega
  have hidx : (values (startBlock n ++ w.flatMap (fun l => imageBlock (letterAut gens l)))).length
      - (n - ↑m) = n * w.length + ↑m := by
    rw [h₁, Nat.mul_succ]; omega
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, factorValue, back,
    hle, ↓reduceIte, Bool.false_eq_true, hidx, h₂, evalAutWord_eq_prod]

private theorem evalAutWord_eq_one_iff (w : List (ℕ × Bool)) :
    evalAutWord gens w = 1 ↔ ∀ m : Fin n, value (imageProgram gens w m) = 1 := by
  simp only [value_imageProgram, mul_inv_eq_one]
  constructor
  · intro h m
    simp [h]
  · intro h
    have e : (evalAutWord gens w).toMonoidHom = MonoidHom.id _ :=
      FreeGroup.ext_hom _ _ fun m => FreeGroup.map_injective Fin.val_injective (by simpa using h m)
    ext x
    exact DFunLike.congr_fun e x

end Images

/-! ### Polynomial time -/

section PolyTime

variable {n k : ℕ} (gens : Fin k → MulAut (FreeGroup (Fin n)))

-- A map of letters that no longer depends on the index once the index reaches `k` is raw
-- polynomial-time.
private theorem polyRaw_letter {β : Type} [MetaMathlibExt.BitstringEncoding β] :
    ∀ (k : ℕ) (f : ℕ × Bool → β), (∀ i, k ≤ i → ∀ b, f (i, b) = f (k, b)) → PolyRaw f
  | 0, f, hf => by
    refine (PolyRaw.ite PolyRaw.snd (PolyRaw.const (f (0, true)))
      (PolyRaw.const (f (0, false)))).congr ?_
    rintro ⟨i, b⟩
    cases b <;> simp [hf i (Nat.zero_le i)]
  | k + 1, f, hf => by
    have ih := polyRaw_letter k (fun p => f (p.1 + 1, p.2)) (fun i hi b => hf (i + 1) (by omega) b)
    have hz : PolyRaw (fun p : ℕ × Bool => decide (p.1 = 0)) :=
      PolyRaw.comp PolyRaw.fst (PolyRaw.of_nat MetaMathlibExt.ComplexityTheory.PolyTime.isZero)
    have hp : PolyRaw (fun p : ℕ × Bool => (p.1 - 1, p.2)) :=
      PolyRaw.pair (PolyRaw.comp PolyRaw.fst
        (PolyRaw.of_nat MetaMathlibExt.ComplexityTheory.PolyTime.pred)) PolyRaw.snd
    refine (PolyRaw.ite hz (PolyRaw.ite PolyRaw.snd (PolyRaw.const (f (0, true)))
      (PolyRaw.const (f (0, false)))) (PolyRaw.comp hp ih)).congr ?_
    rintro ⟨i, b⟩
    rcases i with _ | i
    · cases b <;> simp
    · simp

-- Testing every element of a list is raw polynomial-time.
private theorem polyRaw_all {α δ : Type} [MetaMathlibExt.BitstringEncoding α]
    [MetaMathlibExt.BitstringEncoding δ]
    {h : α → List δ} {g : α → δ → Bool} (hh : PolyRaw h)
    (hg : PolyRaw (fun p : α × δ => g p.1 p.2)) : PolyRaw (fun a => (h a).all (g a)) := by
  have h₁ : PolyRaw (fun a => (h a).flatMap fun d => if g a d then ([] : List Bool) else [true]) :=
    PolyRaw.listFlatMap (f := fun a d => if g a d then ([] : List Bool) else [true]) hh
      (PolyRaw.ite hg PolyRaw.nil (PolyRaw.singleton (PolyRaw.const true)))
  refine (PolyRaw.comp h₁ (PolyRaw.of_bits MetaMathlibExt.ComplexityTheory.PolyTime.isEmpty)).congr
    fun a => ?_
  show ((h a).flatMap fun d => if g a d then ([] : List Bool) else [true]).isEmpty = (h a).all (g a)
  generalize h a = l
  induction l with
  | nil => rfl
  | cons d l ih => cases hd : g a d <;> simp [hd, ih]

-- A conjunction of raw polynomial-time tests indexed by a fixed list is raw polynomial-time.
private theorem polyRaw_all_fixed {α : Type} [MetaMathlibExt.BitstringEncoding α]
    (t : ℕ → α → Bool) :
    ∀ L : List ℕ, (∀ m ∈ L, PolyRaw (t m)) → PolyRaw (fun a => L.all fun m => t m a)
  | [], _ => (PolyRaw.const true).congr fun _ => rfl
  | m :: L, ht => (PolyRaw.boolOp (· && ·) (ht m (by simp))
      (polyRaw_all_fixed t L fun m' hm' => ht m' (by simp [hm']))).congr fun _ => rfl

private theorem polyRaw_imageProgram (m : ℕ) :
    PolyRaw (fun w : List (ℕ × Bool) => imageProgram gens w m) := by
  have hb : PolyRaw (fun l : ℕ × Bool => imageBlock (letterAut gens l)) :=
    polyRaw_letter k _ fun i hi b => by
      simp only [letterAut_of_le gens hi, letterAut_of_le gens le_rfl]
  have hf : PolyRaw (fun p : List (ℕ × Bool) × (ℕ × Bool) => imageBlock (letterAut gens p.2)) :=
    PolyRaw.comp (f := fun p : List (ℕ × Bool) × (ℕ × Bool) => p.2)
      (g := fun l => imageBlock (letterAut gens l)) PolyRaw.snd hb
  exact PolyRaw.append (PolyRaw.append (PolyRaw.const _)
    (PolyRaw.listFlatMap (h := fun w : List (ℕ × Bool) => w)
      (f := fun _ l => imageBlock (letterAut gens l)) PolyRaw.id hf)) (PolyRaw.const _)

open Classical in
private theorem decide_autWord (w : List (ℕ × Bool)) :
    decide ((∀ l ∈ w, l.1 < k) ∧ evalAutWord gens w = 1) =
      ((w.all fun l => decide (l.1 < k)) &&
        (List.range n).all fun m => decide (value (imageProgram gens w m) = 1)) := by
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    evalAutWord_eq_one_iff]
  exact and_congr Iff.rfl ⟨fun h m hm => h ⟨m, hm⟩, fun h m => h m m.isLt⟩

end PolyTime

/--
**The word problem for Aut(Fₙ) is solvable in polynomial time.** Let $n \ge 2$ and let $F_n$ be the
free group on $n$ generators. For every natural number $k$ and every family
$g_0, \dots, g_{k-1}$ of automorphisms of $F_n$ that generates $\operatorname{Aut}(F_n)$, the word
problem of $\operatorname{Aut}(F_n)$ for this family belongs to the complexity class P. Here a word
is a finite list of letters $(i, b)$ with $i \in \mathbb{N}$ and $b$ a boolean, the letter
$(i, \mathrm{true})$ standing for $g_i$ and $(i, \mathrm{false})$ for $g_i^{-1}$, and the word
problem is the decision problem on bitstrings that accepts exactly the bitstrings that decode,
under the canonical bitstring encoding of lists of pairs of a natural number and a boolean, to a
word whose letter indices are all below $k$ and whose product in $\operatorname{Aut}(F_n)$ is the
identity; bitstrings that do not decode to a word are rejected.

Schleimer proves (Theorem 5.2) that the word problem for $\operatorname{Aut}(F_m)$ is solvable in
polynomial time, and observes (Remark 5.1) that changing the generating set alters running times
by at most a multiplicative constant. Thus Problem 16.109 has a polynomial-time solution for
every finite generating family.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems,
Problem 16.109 (V. E. Shpilrain) (not read; unverified); resolution:
S. Schleimer, Polynomial-time word problems, Comment. Math. Helv. 83 (2008),
741-765, Theorem 5.2 (the word problem for Aut(F_m) is polynomial time) and Remark 5.1 (choosing a
different generating set alters running times by at most a multiplicative constant).
-/
public theorem autFreeGroupWordProblemInP_holds : autFreeGroupWordProblemInP := by
  intro n _ k gens _
  classical
  have hg : PolyRaw (fun w : List (ℕ × Bool) =>
      ((w.all fun l => decide (l.1 < k)) &&
        (List.range n).all fun m => decide (value (imageProgram gens w m) = 1))) :=
    PolyRaw.boolOp (· && ·)
      (polyRaw_all (h := fun w : List (ℕ × Bool) => w) (g := fun _ l => decide (l.1 < k))
        PolyRaw.id (PolyRaw.comp (f := fun p : List (ℕ × Bool) × (ℕ × Bool) => p.2)
          (g := fun l : ℕ × Bool => decide (l.1 < k)) PolyRaw.snd (polyRaw_letter k
            (fun l : ℕ × Bool => decide (l.1 < k)) fun i hi b => by simp [Nat.not_lt.mpr hi])))
      (polyRaw_all_fixed _ (List.range n) fun m _ =>
        PolyRaw.comp (polyRaw_imageProgram gens m) polyRaw_value_eq_one)
  have h := PolyRaw.decodeElim
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_bool))
    (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_bool))
    hg false
  change IsPolyTime (autWordProblem gens)
  convert h using 1
  funext x
  unfold autWordProblem
  cases bitDecode (α := List (ℕ × Bool)) x with
  | none => rfl
  | some w => exact decide_autWord gens w

end MathlibExt.GroupTheory.AutFreeGroupWordProblemPolyTimeKourovka16Problem109Wanted
