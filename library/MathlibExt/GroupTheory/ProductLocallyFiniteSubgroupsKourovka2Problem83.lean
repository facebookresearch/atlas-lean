/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Torsion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# A periodic product of locally finite groups

Kourovka Notebook, Archive of Solved Problems, Problem 2.83 (V. P. Shunkov): suppose that a periodic
group `G` is the product of two locally finite subgroups. Is then `G` locally finite?

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.83 (V. P.
Shunkov) (not read; unverified). UnsolvedMath record UM-00700153 (`KOU-2.83`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Conventions: `G = AB` means every element is a product `a b` with `a ∈ A`, `b ∈ B`; locally finite
means every finitely generated subgroup is finite; periodic is `IsMulTorsion G`.

The Archive answers "Not always", citing V. I. Sushchanskii, Math. USSR-Sb. 67 (1990), no. 2,
535-553. `periodicProductLocallyFiniteIsLocallyFinite_refuted` proves this with a group of the
Gupta–Sidki type (N. Gupta and S. Sidki, On the Burnside problem for periodic groups, Math. Z. 182
(1983), 385-388). It acts on finite ternary words, that is, on the vertices of the rooted ternary
tree. The generator `a` rotates the first letter, and `b` acts as `(b, a ^ t, a ^ (2 * t))` on the
three subtrees. The two factors are unions of finite groups obtained by recursion on tree depth.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.ProductLocallyFiniteSubgroupsKourovka2Problem83Wanted

/-- A subgroup is locally finite: each of its finitely generated subgroups is finite. -/
def IsLocallyFiniteSubgroup {G : Type} [Group G] (A : Subgroup G) : Prop :=
  ∀ s : Finset G, (s : Set G) ⊆ A → (Subgroup.closure (s : Set G) : Set G).Finite

/-- Kourovka 2.83 (V. P. Shunkov): a periodic group `G = AB` that is the product of two locally
finite subgroups `A` and `B` is locally finite. -/
def periodicProductLocallyFiniteIsLocallyFinite : Prop :=
  ∀ (G : Type) [Group G], IsMulTorsion G → ∀ A B : Subgroup G,
    IsLocallyFiniteSubgroup A → IsLocallyFiniteSubgroup B →
    (∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) → IsLocallyFiniteSubgroup (⊤ : Subgroup G)

section Helpers

private abbrev D := Fin 3
private abbrev P := Equiv.Perm (List D)

private def node (r : D) (f : D → P) : P where
  toFun
    | [] => []
    | i :: w => (i + r) :: f i w
  invFun
    | [] => []
    | i :: w => (i - r) :: (f (i - r))⁻¹ w
  left_inv := by rintro (_ | ⟨i, w⟩) <;> simp
  right_inv := by rintro (_ | ⟨i, w⟩) <;> simp

private lemma prodNode (r s : D) (f g : D → P) :
    node r f * node s g = node (s + r) (fun i => f (i + s) * g i) := by
  ext w : 1
  cases w with
  | nil => rfl
  | cons i w =>
    change ((i + s + r) :: _) = ((i + (s + r)) :: _)
    rw [add_assoc]
    rfl

private lemma nodeOne : node 0 (fun _ => 1) = 1 := by
  ext w : 1
  cases w with
  | nil => rfl
  | cons i w =>
    change ((i + 0) :: w) = _
    rw [add_zero]
    rfl

private lemma uniqueNode {r s : D} {f g : D → P} (h : node r f = node s g) :
    r = s ∧ f = g := by
  constructor
  · have e := DFunLike.congr_fun h [0]
    have ee := congrArg List.head? e
    change some ((0 : D) + r) = some (0 + s) at ee
    simpa using ee
  · funext i
    ext w : 1
    exact congrArg List.tail (DFunLike.congr_fun h (i :: w)) |>.trans rfl

private def a (r : D) := node r (fun _ => 1)

private lemma addA (r s : D) : a r * a s = a (s + r) := by
  simp [a, prodNode]

private def act (t : D) : List D → List D
  | [] => []
  | i :: w => i :: (if i = 0 then act t w else a (i * t) w)

private lemma actAdd (r s : D) (w : List D) : act r (act s w) = act (s + r) w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    by_cases h : i = 0
    · simp [act, h, ih]
    · simp only [act, ite_eq_right h, mul_add]
      exact congrArg (List.cons i) (DFunLike.congr_fun (addA (i * r) (i * s)) w)

private lemma actZero (w : List D) : act 0 w = w := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [act, ih, a, nodeOne]

private def b (t : D) : P where
  toFun := act t
  invFun := act (-t)
  left_inv w := by simp [actAdd, actZero]
  right_inv w := by simp [actAdd, actZero]

private lemma addB (r s : D) : b r * b s = b (s + r) := by
  ext w : 1
  exact actAdd r s w

private lemma zeroB : b 0 = 1 := by
  ext w : 1
  exact actZero w

private lemma splitB (t : D) :
    b t = node 0 (fun i => if i = 0 then b t else a (i * t)) := by
  ext w : 1
  cases w with
  | nil => rfl
  | cons i w =>
    change act t (i :: w) = (i + 0) :: _
    rw [act, add_zero]
    dsimp only
    split <;> rfl

-- The weight counts occurrences of the directed generator.
private inductive Word : ℕ → D → P → Prop
  | root (r) : Word 0 r (a r)
  | dir (t) : Word 1 0 (b t)
  | mul {m n r s x y} : Word m r x → Word n s y → Word (m + n) (s + r) (x * y)

private lemma emptyWord : Word 0 0 1 := by
  simpa [a, nodeOne] using Word.root 0

private lemma bound (m : D → ℕ) (i : D) : m i ≤ m 0 + m 1 + m 2 := by
  fin_cases i <;> simp <;> omega

-- Section weights sum to the original weight. If one section carries all the
-- weight, every directed letter contributes there and root letters disappear.
private lemma splitWord {n r x} (h : Word n r x) :
    ∃ (f : D → P) (m : D → ℕ) (s : D → D), x = node r f ∧
      m 0 + m 1 + m 2 = n ∧ s 0 + s 1 + s 2 = 0 ∧
      ∀ i, Word (m i) (s i) (f i) ∧ (m i = n → ∃ t, f i = b t) := by
  induction h with
  | root r =>
    exact ⟨_, fun _ => 0, fun _ => 0, rfl, rfl, rfl,
      fun _ => ⟨emptyWord, fun _ => ⟨0, zeroB.symm⟩⟩⟩
  | dir t =>
    refine ⟨_, fun i => if i = 0 then 1 else 0, fun i => i * t, splitB t, rfl, ?_, ?_⟩
    · fin_cases t <;> rfl
    · intro i
      by_cases e : i = 0
      · subst i
        simp only [↓reduceIte, zero_mul]
        exact ⟨Word.dir t, fun _ => ⟨t, rfl⟩⟩
      · simp only [ite_eq_right e]
        exact ⟨Word.root _, by simp⟩
  | @mul k l r s x y _ _ hx hy =>
    obtain ⟨f, m, u, rfl, hm, hu, hf⟩ := hx
    obtain ⟨g, p, v, rfl, hp, hv, hg⟩ := hy
    refine ⟨_, fun i => m (i + s) + p i, fun i => v i + u (i + s), prodNode _ _ _ _, ?_, ?_, ?_⟩
    · have e : m (0 + s) + m (1 + s) + m (2 + s) = k := by
        fin_cases s
        · exact hm
        · change m 1 + m 2 + m 0 = k
          omega
        · change m 2 + m 0 + m 1 = k
          omega
      dsimp only
      omega
    · have e : u (0 + s) + u (1 + s) + u (2 + s) = 0 := by
        fin_cases s
        · exact hu
        · change u 1 + u 2 + u 0 = 0
          calc
            _ = u 0 + u 1 + u 2 := by abel
            _ = 0 := hu
        · change u 2 + u 0 + u 1 = 0
          calc
            _ = u 0 + u 1 + u 2 := by abel
            _ = 0 := hu
      calc
        _ = v 0 + v 1 + v 2 + (u (0 + s) + u (1 + s) + u (2 + s)) := by
          simp only [add_assoc, add_left_comm, add_comm]
        _ = 0 := by rw [hv, e, add_zero]
    · intro i
      refine ⟨(hf _).1.mul (hg _).1, fun h => ?_⟩
      change m (i + s) + p i = k + l at h
      have h₁ := bound m (i + s)
      have := bound p i
      obtain ⟨t, ht⟩ := (hf (i + s)).2 (by omega)
      obtain ⟨z, hz⟩ := (hg i).2 (by omega)
      exact ⟨z + t, by rw [ht, hz, addB]⟩

private lemma fixedOrder (f : D → P) (h : ∀ i, IsOfFinOrder (f i)) :
    IsOfFinOrder (node 0 f) := by
  have pow (n : ℕ) : node 0 f ^ n = node 0 (fun i => f i ^ n) := by
    induction n with
    | zero => simp [nodeOne]
    | succ n ih => simp [pow_succ, ih, prodNode]
  obtain ⟨l, hl, el⟩ := (h 0).exists_pow_eq_one
  obtain ⟨m, hm, em⟩ := (h 1).exists_pow_eq_one
  obtain ⟨n, hn, en⟩ := (h 2).exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨l * m * n, Nat.mul_pos (Nat.mul_pos hl hm) hn, ?_⟩
  rw [pow, ← nodeOne]
  congr 1
  funext i
  fin_cases i
  · change f 0 ^ _ = 1
    rw [pow_mul, pow_mul, el, one_pow, one_pow]
  · change f 1 ^ _ = 1
    rw [Nat.mul_comm l, pow_mul, pow_mul, em, one_pow, one_pow]
  · change f 2 ^ _ = 1
    rw [Nat.mul_comm _ n, pow_mul, en, one_pow]

private lemma cube (r : D) (f : D → P) :
    node r f ^ 3 = node 0 (fun i => f (i + r + r) * f (i + r) * f i) := by
  have e : r + (r + r) = 0 := by fin_cases r <;> rfl
  simp only [pow_succ, pow_zero, one_mul, prodNode, e]

private lemma orderB (t : D) : IsOfFinOrder (b t) := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by decide, ?_⟩
  have e : t + (t + t) = 0 := by fin_cases t <;> rfl
  simp only [pow_succ, pow_zero, one_mul, addB, e, zeroB]

-- A nontrivial root rotation cycles through all three sections. After cubing,
-- each new section has the original weight but trivial root rotation, since
-- the rotations contributed by the two side branches cancel.
private lemma wordOrder {n r x} (h : Word n r x) : IsOfFinOrder x := by
  induction n using Nat.strong_induction_on generalizing r x with
  | ind n ih =>
    have fixed {y} (hy : Word n 0 y) : IsOfFinOrder y := by
      obtain ⟨f, m, s, rfl, hm, _, hf⟩ := splitWord hy
      apply fixedOrder
      intro i
      rcases (bound m i).trans_eq hm |>.lt_or_eq with lt | eq
      · exact ih _ lt (hf i).1
      · obtain ⟨t, ht⟩ := (hf i).2 eq
        rw [ht]
        exact orderB t
    by_cases hr : r = 0
    · subst r
      exact fixed h
    obtain ⟨f, m, s, rfl, hm, hs, hf⟩ := splitWord h
    refine IsOfFinOrder.of_pow (n := 3) ?_ (by decide)
    rw [cube]
    apply fixedOrder
    intro i
    have w := ((hf (i + r + r)).1.mul (hf (i + r)).1).mul (hf i).1
    have cyc {M : Type} [AddCommMonoid M] (q : D → M) :
        q (i + r + r) + q (i + r) + q i = q 0 + q 1 + q 2 := by
      have aux : ∀ j k l : D, j ≠ k → j ≠ l → k ≠ l →
          q j + q k + q l = q 0 + q 1 + q 2 := by
        intro j k l
        fin_cases j <;> fin_cases k <;> fin_cases l <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, Fin.reduceEq,
            not_false_eq_true, forall_const, not_true_eq_false, false_implies,
            zero_ne_one, one_ne_zero, add_assoc, add_comm, add_left_comm] <;>
          exact add_left_comm _ _ _
      have ne : ∀ j t : D, t ≠ 0 → j + t + t ≠ j + t ∧ j + t + t ≠ j ∧ j + t ≠ j := by decide
      exact aux _ _ _ (ne i r hr).1 (ne i r hr).2.1 (ne i r hr).2.2
    have z : s i + (s (i + r) + s (i + r + r)) = 0 := by
      have e := (cyc s).trans hs
      apply Eq.trans _ e
      abel
    rw [cyc, hm, z] at w
    exact fixed w

private lemma invNode (r : D) (f : D → P) :
    (node r f)⁻¹ = node (-r) (fun i => (f (i - r))⁻¹) := by
  apply inv_eq_of_mul_eq_one_right
  simp [prodNode, sub_eq_add_neg, nodeOne]

private def words : Subgroup P where
  carrier := {x | ∃ n r, Word n r x}
  one_mem' := ⟨_, _, emptyWord⟩
  mul_mem' := by
    rintro _ _ ⟨_, _, hx⟩ ⟨_, _, hy⟩
    exact ⟨_, _, hx.mul hy⟩
  inv_mem' := by
    rintro x ⟨n, r, h⟩
    change ∃ m s, Word m s x⁻¹
    induction h with
    | root r =>
      have e : (a r)⁻¹ = a (-r) := by simp [a, invNode]
      rw [e]
      exact ⟨_, _, Word.root _⟩
    | dir t =>
      have e : (b t)⁻¹ = b (-t) := by
        apply inv_eq_of_mul_eq_one_right
        simp [addB, zeroB]
      rw [e]
      exact ⟨_, _, Word.dir _⟩
    | mul _ _ hx hy =>
      obtain ⟨_, _, hx⟩ := hx
      obtain ⟨_, _, hy⟩ := hy
      rw [mul_inv_rev]
      exact ⟨_, _, hy.mul hx⟩

-- The ambient stages allow arbitrary words at the leaves. The finitary
-- stages require identity leaves. The other two families alternate according
-- to the recursion for b. A spine node fixes the first level, so its sections
-- may have different constraints without losing closure under multiplication.
private inductive Kind
  | ambient | finite | spine | branch

open Kind

private def nextKind : Kind → D → Kind
  | spine, i => if i = 0 then spine else branch
  | branch, _ => spine
  | k, _ => k

private lemma stable (k : Kind) {r : D} (h : k = spine → r = 0) (i : D) :
    nextKind k (i + r) = nextKind k i := by
  cases k <;> first | rfl | simp [h rfl]

private def layer (k : Kind) (H : Kind → Subgroup P) : Subgroup P where
  carrier := {x | ∃ r f, x = node r f ∧ (k = spine → r = 0) ∧
    ∀ i, f i ∈ H (nextKind k i)}
  one_mem' := ⟨_, _, nodeOne.symm, fun _ => rfl, fun _ => Subgroup.one_mem _⟩
  mul_mem' := by
    rintro _ _ ⟨r, f, rfl, hr, hf⟩ ⟨s, g, rfl, hs, hg⟩
    refine ⟨_, _, prodNode _ _ _ _, fun e => by rw [hr e, hs e, add_zero], fun i => ?_⟩
    have hi := hf (i + s)
    rw [stable k hs] at hi
    exact Subgroup.mul_mem _ hi (hg i)
  inv_mem' := by
    rintro _ ⟨r, f, rfl, hr, hf⟩
    refine ⟨_, _, invNode _ _, fun e => by rw [hr e, neg_zero], fun i => ?_⟩
    have hi := hf (i - r)
    rw [sub_eq_add_neg, stable k (r := -r) (fun e => by rw [hr e, neg_zero])] at hi
    rw [← sub_eq_add_neg] at hi
    exact Subgroup.inv_mem _ hi

private def cyclic (c : D → P) (z : c 0 = 1)
    (p : ∀ r s, c r * c s = c (s + r)) : Subgroup P where
  carrier := Set.range c
  one_mem' := ⟨0, z⟩
  mul_mem' := by
    rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨_, (p r s).symm⟩
  inv_mem' := by
    rintro _ ⟨r, rfl⟩
    exact ⟨-r, (inv_eq_of_mul_eq_one_right (by rw [p, neg_add_cancel, z])).symm⟩

private def stage : ℕ → Kind → Subgroup P
  | 0, ambient => words
  | 0, finite => ⊥
  | 0, spine => cyclic b zeroB addB
  | 0, branch => cyclic a nodeOne addA
  | n + 1, k => layer k (stage n)

private lemma step (n : ℕ) (k : Kind) : stage n k ≤ stage (n + 1) k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | ambient =>
      rintro x ⟨m, r, h⟩
      obtain ⟨f, p, s, rfl, _, _, hf⟩ := splitWord h
      exact ⟨_, _, rfl, by simp, fun i => ⟨_, _, (hf i).1⟩⟩
    | finite => exact bot_le
    | spine =>
      rintro x ⟨t, rfl⟩
      refine ⟨_, _, splitB t, fun _ => rfl, fun i => ?_⟩
      by_cases e : i = 0
      · simp only [nextKind, e, ↓reduceIte]
        exact ⟨t, rfl⟩
      · simp only [nextKind, ite_eq_right e]
        exact ⟨_, rfl⟩
    | branch =>
      rintro x ⟨t, rfl⟩
      exact ⟨t, fun _ => 1, rfl, by simp, fun _ => Subgroup.one_mem _⟩
  | succ n ih =>
    rintro x ⟨r, f, rfl, hr, hf⟩
    exact ⟨_, _, rfl, hr, fun i => ih _ (hf i)⟩

private lemma stagesMono (k : Kind) : Monotone (fun n => stage n k) :=
  monotone_nat_of_le_succ (fun n => step n k)

private lemma inside (n : ℕ) (k : Kind) : stage n k ≤ stage n ambient := by
  induction n generalizing k with
  | zero =>
    cases k with
    | ambient => exact le_rfl
    | finite => exact bot_le
    | spine =>
      rintro _ ⟨t, rfl⟩
      exact ⟨_, _, Word.dir t⟩
    | branch =>
      rintro _ ⟨t, rfl⟩
      exact ⟨_, _, Word.root t⟩
  | succ n ih =>
    rintro x ⟨r, f, rfl, _, hf⟩
    exact ⟨_, _, rfl, by simp, fun i => ih _ (hf i)⟩

private lemma stageOrder (n : ℕ) {x : P} (h : x ∈ stage n ambient) : IsOfFinOrder x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨_, _, hw⟩ := h
    exact wordOrder hw
  | succ n ih =>
    obtain ⟨r, f, rfl, _, hf⟩ := h
    refine IsOfFinOrder.of_pow (n := 3) ?_ (by decide)
    rw [cube]
    exact fixedOrder _ fun i => ih ((stage n ambient).mul_mem
      ((stage n ambient).mul_mem (hf _) (hf _)) (hf i))

private lemma smallStage (n : ℕ) (k : Kind) (hk : k ≠ ambient) :
    (stage n k : Set P).Finite := by
  induction n generalizing k with
  | zero =>
    cases k with
    | ambient => contradiction
    | finite => simp [stage]
    | spine => exact Set.finite_range b
    | branch => exact Set.finite_range a
  | succ n ih =>
    have hs (i : D) : Finite (stage n (nextKind k i)) := by
      apply (ih _ _).to_subtype
      cases k <;> simp [nextKind] at *
      split <;> simp
    let build (p : D × ((i : D) → stage n (nextKind k i))) :=
      node p.1 (fun i => p.2 i)
    apply (Set.finite_range build).subset
    rintro x ⟨r, f, rfl, _, hf⟩
    exact ⟨⟨r, fun i => ⟨f i, hf i⟩⟩, rfl⟩

private def unionGroup (k : Kind) : Subgroup P := ⨆ n, stage n k

private lemma memUnion {x : P} {k : Kind} :
    x ∈ unionGroup k ↔ ∃ n, x ∈ stage n k :=
  Subgroup.mem_iSup_of_directed (stagesMono k).directed_le

private lemma under {k : Kind} : unionGroup k ≤ unionGroup ambient := by
  intro x hx
  obtain ⟨n, hn⟩ := memUnion.mp hx
  exact memUnion.mpr ⟨n, inside n k hn⟩

private lemma assemble (k : Kind) (r : D) (f : D → P) (hr : k = spine → r = 0)
    (hf : ∀ i, f i ∈ unionGroup (nextKind k i)) : node r f ∈ unionGroup k := by
  choose n hn using fun i => memUnion.mp (hf i)
  exact memUnion.mpr ⟨n 0 + n 1 + n 2 + 1, r, f, rfl, hr,
    fun i => stagesMono _ (bound n i) (hn i)⟩

private def Factors (k : Kind) (x : P) : Prop :=
  ∃ y ∈ unionGroup finite, ∃ z ∈ unionGroup k, x = y * z

private lemma combine (k : Kind) (r : D) (f : D → P)
    (h : ∀ i, Factors (nextKind k i) (f i)) : Factors k (node r f) := by
  unfold Factors at h
  choose y hy z hz e using h
  refine ⟨_, assemble finite r y (by simp) hy, _, assemble k 0 z (fun _ => rfl) hz, ?_⟩
  simp only [prodNode, zero_add, add_zero]
  exact congrArg (node r) (funext e)

private lemma directedFactors (k : Kind) (hk : k = spine ∨ k = branch) (t : D) :
    Factors k (b t) := by
  have hb : Factors spine (b t) :=
    ⟨1, Subgroup.one_mem _, _, memUnion.mpr ⟨0, t, rfl⟩, (one_mul _).symm⟩
  rcases hk with rfl | rfl
  · exact hb
  rw [splitB]
  apply combine
  intro i
  by_cases hi : i = 0
  · simpa only [hi, ↓reduceIte, nextKind] using hb
  simp only [ite_eq_right hi]
  exact ⟨_, assemble finite (i * t) (fun _ => 1) (by simp) (fun _ => Subgroup.one_mem _),
    1, Subgroup.one_mem _, (mul_one _).symm⟩

private lemma nextGood {k : Kind} (hk : k = spine ∨ k = branch) (i : D) :
    nextKind k i = spine ∨ nextKind k i = branch := by
  rcases hk with rfl | rfl
  · by_cases h : i = 0 <;> simp [nextKind, h]
  · exact .inl rfl

private lemma wordFactors {n r x} (h : Word n r x) (k : Kind)
    (hk : k = spine ∨ k = branch) : Factors k x := by
  induction n using Nat.strong_induction_on generalizing r x k with
  | ind n ih =>
    obtain ⟨f, m, s, rfl, hm, _, hf⟩ := splitWord h
    apply combine
    intro i
    rcases (bound m i).trans_eq hm |>.lt_or_eq with lt | eq
    · exact ih _ lt (hf i).1 _ (nextGood hk i)
    obtain ⟨t, ht⟩ := (hf i).2 eq
    rw [ht]
    exact directedFactors _ (nextGood hk i) _

private lemma stageFactors (n : ℕ) {x : P} (h : x ∈ stage n ambient) (k : Kind)
    (hk : k = spine ∨ k = branch) : Factors k x := by
  induction n generalizing x k with
  | zero =>
    obtain ⟨_, _, hw⟩ := h
    exact wordFactors hw k hk
  | succ n ih =>
    obtain ⟨r, f, rfl, _, hf⟩ := h
    exact combine _ _ _ fun i => ih (hf i) _ (nextGood hk i)

-- Every word occurs as the first section of a word fixing the first level.
private lemma liftWord {n r x} (h : Word n r x) :
    ∃ f : D → P, node 0 f ∈ words ∧ f 0 = x := by
  induction h with
  | root t =>
    have hw : a 2 * b t * a 1 ∈ words :=
      ⟨_, _, ((Word.root 2).mul (Word.dir t)).mul (Word.root 1)⟩
    rw [splitB, a, a, prodNode, prodNode] at hw
    refine ⟨_, hw, ?_⟩
    simp
  | dir t =>
    have hw : b t ∈ words := ⟨_, _, Word.dir t⟩
    rw [splitB] at hw
    exact ⟨_, hw, rfl⟩
  | mul _ _ hx hy =>
    obtain ⟨f, hf, rfl⟩ := hx
    obtain ⟨g, hg, rfl⟩ := hy
    have hw := words.mul_mem hf hg
    rw [prodNode] at hw
    exact ⟨_, hw, rfl⟩

private lemma infiniteWords : ¬ (words : Set P).Finite := by
  intro h
  have : Finite words := h.to_subtype
  have lift (x : words) : ∃ f : D → P, node 0 f ∈ words ∧ f 0 = x.val := by
    obtain ⟨_, _, hw⟩ := x.property
    exact liftWord hw
  choose f hf he using lift
  let F : words → words := fun x => ⟨_, hf x⟩
  have inj : Function.Injective F := by
    intro x y e
    apply Subtype.ext
    rw [← he x, ← he y, (uniqueNode (congrArg Subtype.val e)).2]
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective inj
    ⟨a 1, _, _, Word.root 1⟩
  exact zero_ne_one (uniqueNode (congrArg Subtype.val hx)).1

private abbrev G := ↥(unionGroup ambient)

private def factor (k : Kind) : Subgroup G :=
  (unionGroup k).comap (unionGroup ambient).subtype

private lemma localFactor (k : Kind) (hk : k ≠ ambient) :
    IsLocallyFiniteSubgroup (factor k) := by
  classical
  intro s hs
  have cover : ∃ n, ∀ x ∈ s, x.val ∈ stage n k := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert x s _ ih =>
      obtain ⟨n, hn⟩ := ih (fun y hy => hs (Finset.mem_insert_of_mem hy))
      obtain ⟨m, hm⟩ := memUnion.mp (show x.val ∈ unionGroup k from hs (Finset.mem_insert_self _ _))
      refine ⟨max n m, fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact stagesMono k (le_max_right _ _) hm
      · exact stagesMono k (le_max_left _ _) (hn y hy)
  obtain ⟨n, hn⟩ := cover
  have le : Subgroup.closure (s : Set G) ≤ (stage n k).comap (unionGroup ambient).subtype :=
    (Subgroup.closure_le _).mpr fun x hx => hn x hx
  exact ((smallStage n k hk).preimage (Set.injOn_of_injective
    (Subtype.val_injective (p := fun x => x ∈ unionGroup ambient)))).subset le

private lemma notLocal : ¬ IsLocallyFiniteSubgroup (⊤ : Subgroup G) := by
  classical
  intro h
  let A (t : D) : G := ⟨a t, memUnion.mpr ⟨0, _, _, Word.root t⟩⟩
  let B (t : D) : G := ⟨b t, memUnion.mpr ⟨0, _, _, Word.dir t⟩⟩
  let s := Finset.univ.image A ∪ Finset.univ.image B
  let H := Subgroup.closure (s : Set G)
  apply infiniteWords
  apply ((h s (fun _ _ => Subgroup.mem_top _)).image (fun x : G => x.val)).subset
  rintro x ⟨n, r, hw⟩
  induction hw with
  | root t =>
    exact ⟨A t, Subgroup.subset_closure (Finset.mem_union_left _
      (Finset.mem_image_of_mem A (Finset.mem_univ t))), rfl⟩
  | dir t =>
    exact ⟨B t, Subgroup.subset_closure (Finset.mem_union_right _
      (Finset.mem_image_of_mem B (Finset.mem_univ t))), rfl⟩
  | mul _ _ hx hy =>
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    exact ⟨x * y, H.mul_mem hx hy, rfl⟩

end Helpers

/--
Resolved false: the Kourovka Archive answers 2.83 "Not always", citing Sushchanskii (1990). Source:
E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook,
21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.83 (V. P. Shunkov);
resolution: V. I. Sushchanskii, Math. USSR-Sb. 67 (1990), no. 2, 535-553, Kourovka Archive, Problem
2.83: Not always (Sushchanskii), arXiv:1401.0300v49 (not read; unverified).
-/
public theorem periodicProductLocallyFiniteIsLocallyFinite_refuted :
    ¬ periodicProductLocallyFiniteIsLocallyFinite := by
  intro h
  have torsion : IsMulTorsion G := by
    intro x
    obtain ⟨n,hn⟩ := memUnion.mp x.property
    obtain ⟨m,hm,e⟩ := (stageOrder n hn).exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,Subtype.ext (by simpa using e)⟩
  apply notLocal
  apply h G torsion _ _ (localFactor Kind.finite (by simp)) (localFactor Kind.spine (by simp))
  intro x
  obtain ⟨n,hn⟩ := memUnion.mp x.property
  obtain ⟨y,hy,z,hz,e⟩ := stageFactors n hn Kind.spine (.inl rfl)
  exact ⟨⟨y,under hy⟩,hy,⟨z,under hz⟩,hz,Subtype.ext e⟩

end MathlibExt.GroupTheory.ProductLocallyFiniteSubgroupsKourovka2Problem83Wanted
