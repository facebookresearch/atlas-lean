/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Reversing extensions inside a variety of groups

A group in the ambient variety may be an extension of a group in one subvariety by a
normal subgroup in another. We study when those two subvarieties can exchange roles
without changing the class of extensions inside the ambient variety.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import MathlibExt.Algebra.VarietyIdentitiesSharedDefs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace MathlibExt.GroupTheory.CommutativeVarietyProductKourovka2Problem44Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), DOI 10.48550/arXiv.1401.0300, Archive of Solved
Problems, Problem 2.44 (A. I. Mal'cev) (not read; unverified).
UnsolvedMath record UM-00700117 (`KOU-2.44`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

A variety is represented by a set of words in `FreeGroup ℕ`. The predicate `InVariety`
tests those words as identities in a group in `Type`. We compare varieties by their groups,
not by the words chosen to present them. The existence theorem concerns a variety that
contains a nonabelian group and has arbitrarily many distinct subvarieties.
-/

open MathlibExt.Algebra.VarietyIdentitiesShared

/-- **Membership in a product of varieties.**
Let $L_A$ and $L_B$ be sets of words in the free group on countably many generators, defining
varieties $\mathfrak A$ and $\mathfrak B$ respectively. A group $G$ belongs to
$\mathfrak A\mathfrak B$ if and only if some normal subgroup $N$ of $G$ satisfies $L_A$ and
the quotient $G/N$ satisfies $L_B$. A group satisfies a set of words if each word evaluates
to the identity under every assignment of group elements to the generators. -/
def InProduct (LA LB : Set (FreeGroup ℕ)) (G : Type) [Group G] : Prop :=
  ∃ (N : Subgroup G) (_ : N.Normal), InVariety LA N ∧ InVariety LB (G ⧸ N)

/-- **Inclusion of varieties given by laws.**
Let $L_A$ and $L_M$ be sets of words in the free group on countably many generators. The
variety given by $L_A$ is a subvariety of that given by $L_M$ precisely when every group
satisfying all the laws in $L_A$ also satisfies all those in $L_M$. Each law requires its
word to evaluate to the identity under every substitution. -/
def IsSubvariety (LA LM : Set (FreeGroup ℕ)) : Prop :=
  ∀ (G : Type) [Group G], InVariety LA G → InVariety LM G

/-- **Law sets defining the same variety.**
For two sets $L$ and $L'$ of words in the free group on countably many generators, equality
of the varieties means that every group satisfies either both sets of laws or neither.
A group satisfies a set of laws if every word in the set evaluates to the identity under
every substitution of group elements. -/
def SameVariety (L L' : Set (FreeGroup ℕ)) : Prop :=
  ∀ (G : Type) [Group G], InVariety L G ↔ InVariety L' G

/-- **Kourovka Problem 2.44 (commutative relative multiplication of varieties).**
The proposition asserts the existence of a variety $\mathfrak M$ of groups defined by word
identities with three properties. It contains a nonabelian group. For every natural number
$n$, it has $n$ subvarieties that are pairwise distinct as classes of groups. Finally,
for any two subvarieties $\mathfrak A$ and $\mathfrak B$ of $\mathfrak M$ and any group
$G$ in $\mathfrak M$, the group $G$ has a normal subgroup in $\mathfrak A$ with quotient in
$\mathfrak B$ if and only if it has a normal subgroup in $\mathfrak B$ with quotient in
$\mathfrak A$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), DOI 10.48550/arXiv.1401.0300, Archive of Solved
Problems, Problem 2.44 (A. I. Mal'cev) (not read; unverified). -/
def nonabelianVarietyWithCommutativeProductExists : Prop :=
  ∃ LM : Set (FreeGroup ℕ),
    (∃ (G : Type) (_ : Group G), InVariety LM G ∧ ∃ x y : G, x * y ≠ y * x) ∧
    (∀ n : ℕ, ∃ Ls : Fin n → Set (FreeGroup ℕ), (∀ i, IsSubvariety (Ls i) LM) ∧
      ∀ i j, i ≠ j → ¬ SameVariety (Ls i) (Ls j)) ∧
    ∀ LA LB : Set (FreeGroup ℕ), IsSubvariety LA LM → IsSubvariety LB LM →
      ∀ (G : Type) [Group G], InVariety LM G → (InProduct LA LB G ↔ InProduct LB LA G)

open scoped commutatorElement
open FreeGroup

private def laws : Set (FreeGroup ℕ) :=
  {(of 0 ^ 2) ^ 2, ⁅of 0 ^ 2, of 1 ^ 2⁆}

private abbrev Bit := Multiplicative (ZMod 2)

variable {G H : Type} [Group G] [Group H] {L : Set (FreeGroup ℕ)}

private theorem laws_iff : InVariety laws G ↔
    (∀ x : G, (x ^ 2) ^ 2 = 1) ∧ ∀ x y : G, Commute (x ^ 2) (y ^ 2) := by
  constructor
  · intro h
    constructor
    · intro x
      simpa using h _ (Set.mem_insert _ _) (fun _ => x)
    · intro x y
      have hh := h _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        (fun i => if i = 0 then x else y)
      simpa [commutatorElement_eq_one_iff_commute] using hh
  · rintro ⟨hp, hc⟩ w hw g
    rcases hw with rfl | hw
    · simpa using hp (g 0)
    · obtain rfl := Set.mem_singleton_iff.mp hw
      simpa [commutatorElement_eq_one_iff_commute] using hc (g 0) (g 1)

private theorem square_factors (h : InVariety laws G) :
    ∃ (N : Subgroup G) (_ : N.Normal), (∀ x : N, x ^ 2 = 1) ∧ (∀ x : G ⧸ N, x ^ 2 = 1) := by
  obtain ⟨hp, hc⟩ := laws_iff.mp h
  let S := Set.range fun x : G => x ^ 2
  let N := Subgroup.closure S
  have hmem (x : G) : x ^ 2 ∈ N := Subgroup.subset_closure ⟨x, rfl⟩
  have hn : N.Normal := by
    constructor
    intro x hx g
    have hle : N ≤ N.comap (MulAut.conj g).toMonoidHom := by
      unfold N
      rw [Subgroup.closure_le]
      rintro _ ⟨y, rfl⟩
      change MulAut.conj g (y ^ 2) ∈ N
      rw [map_pow]
      exact hmem _
    exact hle hx
  have hcomm : IsMulCommutative N := by
    apply Subgroup.isMulCommutative_closure
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
    exact hc x y
  refine ⟨N, hn, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    apply Subtype.ext
    change x ^ 2 = 1
    induction hx using Subgroup.closure_induction with
    | mem x hx => obtain ⟨y, rfl⟩ := hx; exact hp y
    | one => simp
    | mul x y hx hy ihx ihy =>
      have hxy : Commute x y := setLike_mul_comm (s := N) hx hy
      rw [hxy.mul_pow, ihx, ihy, one_mul]
    | inv x _ ih => rw [inv_pow, ih, inv_one]
  · intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (hmem x)

private theorem map_law (h : InVariety L H) (f : G →* H) {w : FreeGroup ℕ} (hw : w ∈ L)
    (g : ℕ → G) : f (lift g w) = 1 := by
  have e : f.comp (lift g) = lift (f ∘ g) := FreeGroup.ext_hom _ _ fun _ => by simp
  exact (DFunLike.congr_fun e w).trans (h w hw _)

private theorem pull (h : InVariety L H) (f : G →* H) (hf : Function.Injective f) :
    InVariety L G := by
  intro w hw g
  exact hf ((map_law h f hw g).trans f.map_one.symm)

private theorem bit_mem (hL : IsSubvariety L laws) (hH : InVariety L H)
    [Nontrivial H] : InVariety L Bit := by
  obtain ⟨x, hx⟩ := exists_ne (1 : H)
  have hi : ∃ t : H, orderOf t = 2 := by
    by_cases h : x ^ 2 = 1
    · exact ⟨x, orderOf_eq_prime h hx⟩
    · exact ⟨x ^ 2, orderOf_eq_prime ((laws_iff.mp (hL H hH)).1 x) h⟩
  obtain ⟨t, ht⟩ := hi
  have e := zmodCyclicMulEquiv (inferInstance : IsCyclic (Subgroup.zpowers t))
  rw [Nat.card_zpowers, ht] at e
  exact pull (pull hH (Subgroup.zpowers t).subtype Subtype.val_injective)
    e.toMonoidHom e.injective

private theorem elementary_mem (hL : IsSubvariety L laws) (hH : InVariety L H)
    [Nontrivial H] (hsq : ∀ x : G, x ^ 2 = 1) : InVariety L G := by
  have hinv (x : G) : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hsq x)
  let : CommGroup G :=
    { ‹Group G› with
      mul_comm := fun a b => by rw [← hinv (a * b), mul_inv_rev, hinv, hinv] }
  let : Module (ZMod 2) (Additive G) :=
    AddCommGroup.zmodModule fun x => congrArg Additive.ofMul (hsq x.toMul)
  intro w hw g
  by_contra h
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2)
    (show Additive.ofMul (lift g w) ≠ 0 from h)
  exact hf (map_law (bit_mem hL hH) (AddMonoidHom.toMultiplicative f.toAddMonoidHom) hw g)

private theorem swap_product {A B : Set (FreeGroup ℕ)} (hA : IsSubvariety A laws)
    (hB : IsSubvariety B laws) (hG : InVariety laws G) (h : InProduct A B G) :
    InProduct B A G := by
  obtain ⟨N, hn, ha, hb⟩ := h
  let e : (⊤ : Subgroup G) ≃* G ⧸ (⊥ : Subgroup G) :=
    Subgroup.topEquiv.trans QuotientGroup.quotientBot.symm
  by_cases hbot : N = ⊥
  · subst N
    have htop : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_iff.mpr rfl
    exact ⟨⊤, inferInstance, pull hb e.toMonoidHom e.injective, fun _ _ _ => Subsingleton.elim _ _⟩
  by_cases htop : N = ⊤
  · subst N
    exact ⟨⊥, inferInstance, fun _ _ _ => Subsingleton.elim _ _,
      pull ha e.symm.toMonoidHom e.symm.injective⟩
  have : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hbot
  have : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr htop
  obtain ⟨K, hk, hs, hq⟩ := square_factors hG
  exact ⟨K, hk, elementary_mem hB hb hs, elementary_mem hA ha hq⟩

private def word : ℕ → FreeGroup ℕ
  | 0 => of 0
  | k + 1 => ⁅word k, of (k + 1)⁆

private abbrev Wreath (n : ℕ) := Bit ≀ᵣ (Fin n → Bit)

private theorem wreath_mem (n : ℕ) : InVariety laws (Wreath n) := by
  have two : ∀ b : Bit, b * b = 1 := by decide
  have hr (a : Wreath n) : (a ^ 2).right = 1 := by
    ext i
    simp [pow_two, two]
  apply laws_iff.mpr
  constructor
  · intro a
    rw [pow_two (a ^ 2)]
    ext i <;> simp [hr, two]
  · intro a b
    change a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2
    ext i <;> simp [hr, mul_comm]

private theorem word_fails (n : ℕ) : ¬ IsGroupLaw (Wreath n) (word n) := by
  classical
  obtain ⟨t, ht⟩ := exists_ne (1 : Bit)
  let g : ℕ → Wreath n
    | 0 => ⟨fun x => if x = 1 then t else 1, 1⟩
    | k + 1 => RegularWreathProduct.inl (if h : k < n then Pi.mulSingle ⟨k, h⟩ t else 1)
  let a (k : ℕ) := lift g (word k)
  have aux (k : ℕ) (hk : k ≤ n) : (a k).right = 1 ∧ (a k).left 1 = t ∧
      ∀ (i : Fin n), k ≤ i.val → ∀ x : Fin n → Bit, x i ≠ 1 → (a k).left x = 1 := by
    induction k with
    | zero =>
      simp only [a, word, lift_apply_of, g]
      refine ⟨trivial, by simp, ?_⟩
      intro i _ x hx
      exact ite_eq_right (fun h => hx (congrFun h i))
    | succ k ih =>
      obtain ⟨hr, hl, hs⟩ := ih (by omega)
      let j : Fin n := ⟨k, hk⟩
      let q : Fin n → Bit := Pi.mulSingle j t
      have e : a (k + 1) = ⁅a k, RegularWreathProduct.inl q⁆ := by
        simp [a, word, g, show k < n from hk, q, j]
      have step (x : Fin n → Bit) :
          (a (k + 1)).left x = (a k).left x * ((a k).left (q⁻¹ * x))⁻¹ := by
        simp [e, commutatorElement_def, hr]
      refine ⟨by simp [e, commutatorElement_def, hr], ?_, ?_⟩
      · rw [step, hl, mul_one, hs j le_rfl q⁻¹ (by simp [q, ht]), inv_one, mul_one]
      · intro i hi x hx
        have hij : i ≠ j := fun h => by subst i; simp [j] at hi
        have hx' : (q⁻¹ * x) i ≠ 1 := by simp [q, Pi.mulSingle_eq_of_ne hij, hx]
        rw [step, hs i (by omega) _ hx, hs i (by omega) _ hx', inv_one, mul_one]
  intro h
  exact ht ((aux n le_rfl).2.1.symm.trans (congrArg (fun w : Wreath n => w.left 1) (h g)))

private theorem word_eventually_holds (n : ℕ) : ∃ k, IsGroupLaw (Wreath n) (word k) := by
  have hp : IsPGroup 2 (Wreath n) := by
    intro x
    refine ⟨2, ?_⟩
    rw [pow_two (2 : ℕ), pow_mul]
    exact (laws_iff.mp (wreath_mem n)).1 x
  obtain ⟨k, hk⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hp.isNilpotent
  refine ⟨k, fun g => ?_⟩
  have mem (i : ℕ) : lift g (word i) ∈ (⊤ : Subgroup (Wreath n)).lowerCentralSeries i := by
    induction i with
    | zero => exact Subgroup.mem_top _
    | succ i ih =>
      rw [word, map_commutatorElement, Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator ih (Subgroup.mem_top _)
  exact Subgroup.mem_bot.mp (hk ▸ mem k)

private theorem many_subvarieties (n : ℕ) :
    ∃ Ls : Fin n → Set (FreeGroup ℕ), (∀ i, IsSubvariety (Ls i) laws) ∧
      ∀ i j, i ≠ j → ¬ SameVariety (Ls i) (Ls j) := by
  classical
  let first (r : ℕ) := Nat.find (word_eventually_holds r)
  have unbounded (r : ℕ) : ∃ k > r, k ∈ Set.range first := by
    refine ⟨first r, ?_, r, rfl⟩
    by_contra! h
    apply word_fails r
    have hmono : ∀ k ≥ first r, IsGroupLaw (Wreath r) (word k) := by
      intro k hk
      induction hk with
      | refl => exact Nat.find_spec (word_eventually_holds r)
      | step _ ih =>
        intro g
        rw [word, map_commutatorElement, ih g]
        simp
    exact hmono _ h
  obtain ⟨f, hf, hmem⟩ := Nat.exists_strictMono_subsequence unbounded
  let Ls (i : Fin n) := insert (word (f i)) laws
  have sep (i j : Fin n) (hij : i < j) : ¬ IsSubvariety (Ls j) (Ls i) := by
    intro h
    obtain ⟨r, hr⟩ := hmem j
    have hj : InVariety (Ls j) (Wreath r) := by
      rintro w (rfl | hw)
      · rw [← hr]
        exact Nat.find_spec (word_eventually_holds r)
      · exact wreath_mem r w hw
    have hlt : f i < first r := hr.symm ▸ hf (show i.val < j.val from hij)
    exact Nat.find_min (word_eventually_holds r) hlt (h _ hj _ (Set.mem_insert _ _))
  refine ⟨Ls, fun i G _ h w hw => h w (Set.mem_insert_of_mem _ hw), ?_⟩
  intro i j hij h
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact sep i j hlt (fun G _ => (h G).mpr)
  · exact sep j i hlt (fun G _ => (h G).mp)

/-- **A non-abelian variety with commutative relative product.**
There is a variety $\mathfrak M$ of groups defined by word identities with the following
symmetry. For any subvarieties $\mathfrak A$ and $\mathfrak B$ of $\mathfrak M$ and any
group $G$ in $\mathfrak M$, the group $G$ has a normal subgroup in $\mathfrak A$ with
quotient in $\mathfrak B$ if and only if it has a normal subgroup in $\mathfrak B$ with
quotient in $\mathfrak A$. Moreover, $\mathfrak M$ contains a nonabelian group and has,
for every natural number $n$, at least $n$ distinct subvarieties, counted as classes of
groups rather than by their defining laws.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), DOI 10.48550/arXiv.1401.0300, Archive of Solved
Problems, Problem 2.44 (A. I. Mal'cev) (not read; unverified).
For a prime $p$, let $\mathfrak A_p$ denote the variety of abelian groups satisfying
$x^p=1$. The example $\mathfrak A_p\mathfrak A_p$ is credited to Yu. M. Gorchakov, talk of
21 June 1967, Krasnoyarsk (not read; unverified).
-/
public theorem nonabelianVarietyWithCommutativeProductExists_holds :
    nonabelianVarietyWithCommutativeProductExists := by
  refine ⟨laws, ⟨Wreath 1, inferInstance, wreath_mem 1, ?_⟩, many_subvarieties, ?_⟩
  · by_contra! hc
    apply word_fails 1
    intro g
    simp only [word, map_commutatorElement, lift_apply_of, commutatorElement_eq_one_iff_commute]
    exact hc _ _
  · intro A B hA hB G _ hG
    exact ⟨swap_product hA hB hG, swap_product hB hA hG⟩

end MathlibExt.GroupTheory.CommutativeVarietyProductKourovka2Problem44Wanted
