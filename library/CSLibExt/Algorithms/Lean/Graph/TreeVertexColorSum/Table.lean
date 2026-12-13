/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.FinRange
import Batteries.Data.Vector.Lemmas

/-!
# Eliminating leaves from a vertex-color cost table

A row records the cost conditional on a vertex's color. A leaf may use any color other
than its parent's. Store one cheapest color and a different backup cheapest among the
remaining colors; these two choices serve every possible parent color, even with ties.
Add the winning cost to the parent row, then recover the leaf's color after solving the
smaller tree. Unary rows may have arbitrary natural costs.
-/

public section

namespace Cslib.Algorithms.Lean.TreeVertexColorSum

open Finset

variable {n m : ℕ}

/-- **Support of a rooted leaf order.** The vertices consist of the final root and all
leaf vertices removed before it. Each pair lists a leaf first and its parent second.

Source: the parent-child subproblems of Ito et al., [§3.3, pp. 10–11](https://arxiv.org/pdf/2509.15080v1#page=11),
are represented here in leaf elimination order. -/
@[expose] def support (r : Fin n) : List (Fin n × Fin n) → Finset (Fin n)
  | [] => {r}
  | (x,_)::es => insert x (support r es)

/-- **Valid order for eliminating leaf vertices.** When a leaf is removed its parent
must remain, and the leaf must not occur in the remaining support.

Source: the rooted-tree recurrence of Ito et al., [§3.3](https://arxiv.org/pdf/2509.15080v1#page=11);
the list certificate is used here. -/
@[expose] def LeafOrder (r : Fin n) : List (Fin n × Fin n) → Prop
  | [] => True
  | (x,y)::es => x ∉ support r es ∧ y ∈ support r es ∧ LeafOrder r es

/-- **Endpoints of a leaf link stay in the support.** Both endpoints of every recorded
edge belong to the represented tree.

Source: proved here for the leaf-ordered form of the tree recurrence in Ito et al.,
[§3.3](https://arxiv.org/pdf/2509.15080v1#page=11). -/
theorem endpoints {r : Fin n} {es} (ord : LeafOrder r es) {f} (m : f ∈ es) :
    f.1 ∈ support r es ∧ f.2 ∈ support r es := by
  induction es with
  | nil => simp at m
  | cons q es ih =>
    obtain ⟨x,y⟩ := q; rcases List.mem_cons.mp m with rfl | tail
    · exact ⟨mem_insert_self ..,mem_insert_of_mem ord.2.1⟩
    · have h := ih ord.2.2 tail; exact ⟨mem_insert_of_mem h.1,mem_insert_of_mem h.2⟩

private abbrev C (m : ℕ) := Fin (m + 2)
private abbrev Rows (n m : ℕ) := Vector (Vector ℕ (m + 2)) n

private def first (a : Vector ℕ (m + 2)) : C m :=
  (List.finRange (m + 2)).minOn (fun i => a[i]) (by simp)
private def other (t : C m) := ((List.finRange (m + 2)).erase t)
private theorem others {t : C m} {i} : i ∈ other t ↔ i ≠ t := by
  rw [other,(List.nodup_finRange _).mem_erase_iff]; simp
private theorem nonempty (t : C m) : other t ≠ [] := by
  by_cases e : t = 0
  · exact List.ne_nil_of_mem (others.mpr (show (1 : C m) ≠ t by simp [e]))
  · exact List.ne_nil_of_mem (others.mpr (Ne.symm e))
private def picks (a : Vector ℕ (m + 2)) : C m × C m :=
  let t := first a
  (t,(other t).minOn (fun i => a[i]) (nonempty t))
private def choose (p : C m × C m) (parent : C m) := if p.1 = parent then p.2 else p.1

private theorem first_le (a : Vector ℕ (m + 2)) (i : C m) : a[first a] ≤ a[i] :=
  List.apply_minOn_le_of_mem (f := fun j => a[j]) (List.mem_finRange i)

private theorem choice_spec (a : Vector ℕ (m + 2)) (t : C m) :
    choose (picks a) t ≠ t ∧ ∀ j ≠ t, a[choose (picks a) t] ≤ a[j] := by
  by_cases same : first a = t
  · subst t; simp only [choose,picks,ite_true]
    exact ⟨others.mp List.minOn_mem,fun _ hj => List.apply_minOn_le_of_mem
      (f := fun i => a[i]) (others.mpr hj)⟩
  · have h : choose (picks a) t = first a := ite_eq_right same
    simp only [h]; exact ⟨same,fun j _ => first_le a j⟩

private def adjusted (a : Rows n m) (x y : Fin n) (p : C m × C m) : Rows n m :=
  a.set y (Vector.ofFn fun t : C m => a[y][t] + a[x][choose p t])

/-- **Minimum sum of unary color costs on a rooted tree order.** The palette has at
least two colors. For every leaf, add its cheapest color compatible with each possible
parent color to the parent's row. Return both the minimum and vertex labels witnessing it;
only labels on the support are relevant.

Source: Ito, Kakimura, Kamiyama, Kobayashi and Okamoto,
[§3.3, proof of Theorem 7, p. 11](https://arxiv.org/pdf/2509.15080v1#page=11), for the
singleton-bundle recurrence. The two-choice update and arbitrary unary rows are developed here. -/
def eliminate (r : Fin n) (es : List (Fin n × Fin n)) (a : Vector (Vector ℕ (m + 2)) n) :
    ℕ × (Fin n → Fin (m + 2)) := match es with
  | [] => let best := first (a[r]); (a[r][best],fun _ => best)
  | (x,y)::tail =>
    let p := picks (a[x])
    let z := eliminate r tail (adjusted a x y p)
    (z.1,Function.update z.2 x (choose p (z.2 y)))

private def bill (S : Finset (Fin n)) (a : Rows n m) (c : Fin n → C m) := ∑ v ∈ S, a[v][c v]

private theorem bill_adjust {S : Finset (Fin n)} {y} (hy : y ∈ S) (a : Rows n m) (x p c) :
    bill S (adjusted a x y p) c = bill S a c + a[x][choose p (c y)] := by
  have eq (i : Fin n) : (adjusted a x y p)[i][c i] = a[i][c i] +
      (if i = y then a[x][choose p (c y)] else 0) := by
    by_cases h : i = y
    · subst i; simp [adjusted]
    · simp [adjusted,h,Fin.val_inj,Ne.symm h]
  unfold bill; simp_rw [eq]; rw [sum_add_distrib]; simp [hy]

/-- **Global optimality of the conditional-color recurrence.** On any valid rooted order
the returned labels differ across every parent link. Their cost on the support is the
reported value, no greater than the cost of any other assignment that separates those links.

Source: Ito et al., [§3.3, proof of Theorem 7](https://arxiv.org/pdf/2509.15080v1#page=11),
for the independent child minima. This version proves optimality for arbitrary unary costs. -/
theorem eliminate_spec (r : Fin n) (es) (ord : LeafOrder r es) (a : Vector (Vector ℕ (m + 2)) n) :
    let z := eliminate r es a
    (∀ e ∈ es, z.2 e.1 ≠ z.2 e.2) ∧ (∑ v ∈ support r es, a[v][z.2 v]) = z.1 ∧
      ∀ c : Fin n → Fin (m + 2), (∀ e ∈ es, c e.1 ≠ c e.2) →
        z.1 ≤ ∑ v ∈ support r es, a[v][c v] := by
  induction es generalizing a with
  | nil => simpa [eliminate,support] using (fun c : Fin n → C m => first_le (a[r]) (c r))
  | cons e es ih =>
    obtain ⟨x,y⟩ := e; obtain ⟨fresh,inside,valid⟩ := ord
    let p := picks (a[x]); let b := adjusted a x y p; let z := eliminate r es b
    let d := Function.update z.2 x (choose p (z.2 y))
    have keep {v} (mv : v ∈ support r es) : d v = z.2 v :=
      Function.update_of_ne (show v ≠ x from fun eq => fresh (eq ▸ mv)) ..
    have hit : d x = choose p (z.2 y) := Function.update_self ..
    obtain ⟨ok,cost,least⟩ := ih valid b
    change (∀ e ∈ (x,y)::es, d e.1 ≠ d e.2) ∧ bill (insert x (support r es)) a d = z.1 ∧ _
    refine ⟨?_,?_,?_⟩
    · intro f mf; rcases List.mem_cons.mp mf with rfl | tail
      · change d x ≠ d y; rw [hit,keep inside]; exact (choice_spec (a[x]) _).1
      · rw [keep (endpoints valid tail).1,keep (endpoints valid tail).2]; exact ok f tail
    · have same : bill (support r es) a d = bill (support r es) a z.2 :=
        sum_congr rfl (fun v mv => congrArg (fun i : C m => a[v][i]) (keep mv))
      change bill (support r es) b z.2 = z.1 at cost
      rw [show bill (insert x (support r es)) a d = a[x][d x] + bill (support r es) a d from
        sum_insert fresh,same,congrArg (fun i : C m => a[x][i]) hit,add_comm]
      exact (bill_adjust inside a x p z.2).symm.trans cost
    · intro c proper; have low := least c (fun e h => proper e (.tail _ h))
      change z.1 ≤ bill (support r es) b c at low; rw [bill_adjust inside] at low
      have improve := (choice_spec (a[x]) (c y)).2 (c x) (proper (x,y) (.head _))
      change z.1 ≤ ∑ v ∈ insert x (support r es), a[v][c v]; rw [sum_insert fresh]
      change z.1 ≤ a[x][c x] + bill (support r es) a c
      dsimp only [p] at low; omega

end Cslib.Algorithms.Lean.TreeVertexColorSum
