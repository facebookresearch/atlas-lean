/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Finitely presented orderable groups with insoluble word problem (Kourovka Notebook Problem 17.29)

Kourovka Notebook, Archive of Solved Problems, Problem 17.29 (V. V. Bludov, A. M. W. Glass):
construct a finitely presented orderable group with insoluble word problem.
-/

module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import MathlibExt.GroupTheory.WordProblemSolvableShared

import MathlibExt.GroupTheory.OrderableWordProblem.DoubleCosets
import MathlibExt.GroupTheory.OrderableWordProblem.GraphExtension
import Mathlib.Computability.Reduce
import Mathlib.GroupTheory.Commutator.Basic

namespace MathlibExt.GroupTheory.OrderableWordProblem

variable {G : Type} [Group G] {k : ℕ} {φ : FreeGroup (Fin k) →* G}

-- The words are signed lists over the fixed finite generating family. No
-- reduction or equality test in the target group enters their construction.
private def Spells (φ : FreeGroup (Fin k) →* G) (g : ℕ → G) :=
  ∃ w : ℕ → List (Fin k × Bool), Primrec w ∧ ∀ n, φ (FreeGroup.mk (w n)) = g n

private lemma Spells.mul {g h : ℕ → G} (hg : Spells φ g) (hh : Spells φ h) :
    Spells φ (fun n => g n * h n) := by
  obtain ⟨v, hv, ev⟩ := hg
  obtain ⟨w, hw, ew⟩ := hh
  exact ⟨_, Primrec.list_append.comp hv hw, fun n => by rw [← FreeGroup.mul_mk, map_mul, ev, ew]⟩

private lemma Spells.power (hφ : Function.Surjective φ) (b : G) :
    Spells φ (fun n => b ^ address n) := by
  obtain ⟨u, rfl⟩ := hφ b
  let w := u.toWord
  let rep := Nat.rec (motive := fun _ => List (Fin k × Bool)) [] (fun _ t => w ++ t)
  have hr : Primrec (fun n => rep (address n)) :=
    (Primrec.nat_rec (g := fun (_ : ℕ) z => w ++ z.2) (Primrec.const ([] : List (Fin k × Bool)))
      (Primrec.list_append.comp (Primrec.const w) (Primrec.snd.comp Primrec.snd))).comp
        Primrec.id address_primrec
  refine ⟨_, hr, fun n => ?_⟩
  dsimp only
  generalize address n = m
  induction m with
  | zero => rw [pow_zero]; exact map_one φ
  | succ m ih =>
    change φ (FreeGroup.mk (u.toWord ++ rep m)) = _
    rw [← FreeGroup.mul_mk, map_mul, FreeGroup.mk_toWord, ih, pow_succ']

private lemma query (hφ : Function.Surjective φ) (a z b x : G) :
    let w := fun n => b ^ address n * x * (b ^ address n)⁻¹
    let r := fun n => w n * z * (w n)⁻¹
    Spells φ (fun n => a * r n * a⁻¹ * (r n)⁻¹) := by
  intro w r
  have fixed (g : G) : Spells φ (fun _ => g) := by
    obtain ⟨u, rfl⟩ := hφ g
    exact ⟨_, Primrec.const u.toWord, fun _ => by rw [FreeGroup.mk_toWord]⟩
  have hw (u : G) : Spells φ (fun n => b ^ address n * u * (b ^ address n)⁻¹) := by
    simpa only [inv_pow] using
      ((Spells.power hφ b).mul (fixed u)).mul (.power hφ b⁻¹)
  have hi : Spells φ (fun n => (w n)⁻¹) := by
    simpa only [w, mul_inv_rev, inv_inv, mul_assoc] using hw x⁻¹
  have hr (u : G) := ((hw x).mul (fixed u)).mul hi
  have hs : Spells φ (fun n => (r n)⁻¹) := by
    simpa only [r, w, mul_inv_rev, inv_inv, mul_assoc] using hr z⁻¹
  exact (((fixed a).mul (hr z)).mul (fixed a⁻¹)).mul hs

end MathlibExt.GroupTheory.OrderableWordProblem

@[expose] public section

namespace MathlibExt.GroupTheory.FinitelyPresentedOrderableWordProblemKourovka17Problem29Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 17.29 (V. V.
Bludov, A. M. W. Glass). UnsolvedMath record UM-00701331 (`KOU-17.29`), dataset
ulamai/UnsolvedMath
v1.8.0, CC BY 4.0.

"Construct" is formalized as existence. Orderable means two-sided orderable: a linear order
invariant under left and right multiplication. Finitely presented is Mathlib's
`Group.IsFinitelyPresented`; the word problem for a finite generating family `gens : Fin k → G` is
the set of words spelling `1`, insoluble when not computable: the shared predicate
`WordProblemSolvable (FreeGroup.lift gens)` of `MathlibExt.GroupTheory.WordProblemSolvableShared`
fails.
-/

open MathlibExt.GroupTheory.WordProblemSolvableShared

/-- **Bi-invariant linear orders on a group.** For a group $G$, the bi-invariant orders of $G$ are
the linear orders $\le$ on $G$ (reflexive, antisymmetric, transitive and total relations) that are
invariant under left and right multiplication: for all $a, b, c \in G$, $a \le b$ implies
$ca \le cb$ and $ac \le bc$. -/
def biOrders (G : Type*) [Group G] : Set (G → G → Prop) :=
  {r | IsLinearOrder G r ∧ ∀ a b c : G, r a b → r (c * a) (c * b) ∧ r (a * c) (b * c)}

/-- **Kourovka Problem 17.29 (V. V. Bludov, A. M. W. Glass).** The statement that there is a
finitely presented group $G$ that admits a bi-invariant linear order and has a finite generating
family $g_1, \dots, g_k$ for which the word problem is insoluble: no algorithm decides, given a word
in the $g_i$ and their inverses, whether it equals $1$ in $G$. -/
def finitelyPresentedOrderableInsolubleWordProblem : Prop :=
  ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ (biOrders G).Nonempty ∧
    ∃ (k : ℕ) (gens : Fin k → G), Subgroup.closure (Set.range gens) = ⊤ ∧
      ¬ WordProblemSolvable (FreeGroup.lift gens)

/--
**Bludov–Glass: a finitely presented orderable group with insoluble word problem.** There is a
finitely presented group $G$ that admits a bi-invariant linear order and has a finite generating
family $g_1, \dots, g_k$ for which the word problem is insoluble: no algorithm decides, given a word
in the $g_i$ and their inverses, whether it equals $1$ in $G$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 17.29 (V. V.
Bludov, A. M. W. Glass); resolution: V. V. Bludov and A. M. W. Glass, Bull. London Math. Soc. 44
(2012), 85-98, Kourovka Archive, Problem 17.29 (Such a group is constructed).
-/
public theorem finitelyPresentedOrderableInsolubleWordProblem_holds :
    finitelyPresentedOrderableInsolubleWordProblem := by
  obtain ⟨A, C, E, hA, hC, hE, j, d, b, x, hard⟩ :=
    MathlibExt.GroupTheory.OrderableWordProblem.exists_double_coset_test
  obtain ⟨G, g, fp, ⟨o, ho⟩, f, a, z, he⟩ :=
    MathlibExt.GroupTheory.OrderableWordProblem.graph_test j d
  let _ := o
  obtain ⟨k, φ, hφ, _⟩ := fp.out
  let gens := FreeGroup.lift.symm φ
  have eq : FreeGroup.lift gens = φ := FreeGroup.lift.apply_symm_apply φ
  refine ⟨G, g, fp, ⟨o.le, inferInstance, fun a b c hab => ho a b hab c⟩, k, gens, ?_, ?_⟩
  · rw [← FreeGroup.lift_surjective_iff_closure_range_eq_top, eq]
    exact hφ
  · rw [eq]
    intro hc
    let i := f.comp (MonoidHom.inl (FreeGroup A) (FreeGroup A))
    obtain ⟨w, hw, ev⟩ := MathlibExt.GroupTheory.OrderableWordProblem.query hφ a z
      (i (FreeGroup.of b)) (i (FreeGroup.of x))
    apply hard
    apply ComputablePred.computable_of_manyOneReducible _ hc
    refine ⟨w, hw.to_comp, fun n => ?_⟩
    dsimp only
    rw [ev]
    dsimp only
    rw [← commutatorElement_def, commutatorElement_eq_one_iff_commute, ← he]
    rw [← map_pow i, ← map_inv i, ← map_mul i, ← map_mul i]
    rfl

end MathlibExt.GroupTheory.FinitelyPresentedOrderableWordProblemKourovka17Problem29Wanted
