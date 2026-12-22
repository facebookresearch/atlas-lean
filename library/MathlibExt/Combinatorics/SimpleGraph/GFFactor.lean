/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Factors with a window of one in dense graphs

A graph on a finite vertex type `V` is a `G : Finset (Finset V)` whose edges all have two
vertices. For `g, f : V → ℕ`, a *$(g,f)$-factor* of `G` is a subgraph `F ⊆ G` with
$g(v) \le d_F(v) \le f(v)$ for every vertex `v`, where $d_F(v)$ is `degree F v`.

Lovász's $(g,f)$-factor theorem (L. Lovász, *Subgraphs with prescribed valencies*, J. Combin.
Theory 8 (1970), 391–416 (not read; unverified)) characterizes when a $(g,f)$-factor with $g < f$
exists. In the proof of the Erdős–Faber–Lovász theorem (D. Y. Kang, T. Kelly, D. Kühn, A. Methuku
and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618,
Claim 1 in the proof of Lemma 10.4, numbering as in arXiv:2101.04698v2) it is applied with
$g = f - 1$ to a graph of minimum degree at least $(1 - 3\rho)n$ with
$\rho n / 4 \le f \le 2 \rho n$. This file proves that dense case directly, by an augmenting
argument on a largest subgraph with $d_F \le f$; it does not prove Lovász's theorem in general.

## Main results

* `exists_factor_of_forall_sum_lt`: an $(f - 1, f)$-factor exists when, for every vertex `u` and
  every set `A` of neighbours of `u` with $d_G(u) + 2 \le |A| + f(u)$, the vertices outside
  $A \cup \{u\}$ carry less total `f` than `A`.
* `exists_factor_of_minDegree`: the dense case used by Kang–Kelly–Kühn–Methuku–Osthus. If every
  edge lies in a vertex set `W` with $|W| \le n$, every vertex of `W` has degree at least
  $(1 - 3\rho) n$, $0 < \rho \le 1/45$ and $\rho n / 4 \le f(w) \le 2 \rho n$ on `W`, then `G` has
  a subgraph `F` with $f(w) - 1 \le d_F(w) \le f(w)$ for every $w \in W$.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

variable {V : Type*} [DecidableEq V]

-- Adding a new edge $e$ to $F$ raises the degree of each vertex of $e$ by one and leaves the
-- other degrees unchanged.
private theorem degree_insert {F : Finset (Finset V)} {e : Finset V} (he : e ∉ F) (v : V) :
    degree (insert e F) v = degree F v + if v ∈ e then 1 else 0 := by
  unfold degree
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun h' => he (Finset.mem_filter.1 h').1)]
  · simp

-- Removing an edge $e$ of $F$ lowers the degree of each vertex of $e$ by one and leaves the
-- other degrees unchanged.
private theorem degree_erase_add {F : Finset (Finset V)} {e : Finset V} (he : e ∈ F) (v : V) :
    degree (F.erase e) v + (if v ∈ e then 1 else 0) = degree F v := by
  unfold degree
  rw [Finset.filter_erase]
  split_ifs with h
  · have hmem : e ∈ F.filter fun f => v ∈ f := Finset.mem_filter.2 ⟨he, h⟩
    rw [Finset.card_erase_of_mem hmem]
    have : 0 < (F.filter fun f => v ∈ f).card := Finset.card_pos.2 ⟨e, hmem⟩
    omega
  · rw [Finset.erase_eq_of_notMem (a := e) (s := F.filter fun f => v ∈ f)
      (fun h' => h (Finset.mem_filter.1 h').2)]
    simp

-- A two-element set containing $x$ is $\{x, y\}$ for some $y \ne x$.
theorem exists_eq_pair_of_card_eq_two {e : Finset V} (he : e.card = 2) {x : V} (hx : x ∈ e) :
    ∃ y, y ≠ x ∧ e = {x, y} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact ⟨b, hab.symm, rfl⟩
  · rw [Finset.mem_singleton] at hx
    subst hx
    exact ⟨a, hab, Finset.pair_comm _ _⟩

-- In a graph whose edges have two vertices, an edge $\{u, x\}$ has $u \ne x$.
theorem ne_of_pair_mem {G : Finset (Finset V)} (hG : ∀ e ∈ G, e.card = 2) {u x : V}
    (h : ({u, x} : Finset V) ∈ G) : u ≠ x := by
  rintro rfl
  have := hG _ h
  simp at this

-- In a graph whose edges have two vertices, a set $A$ of vertices $x$ with $\{u, x\} \in G$ has
-- $|A| \le d_G(u)$.
private theorem card_le_degree {G : Finset (Finset V)} (hG : ∀ e ∈ G, e.card = 2) {u : V}
    {A : Finset V} (hA : ∀ x ∈ A, ({u, x} : Finset V) ∈ G) : A.card ≤ degree G u := by
  refine Finset.card_le_card_of_injOn (fun x => ({u, x} : Finset V)) (fun x hx => ?_)
    (fun x hx y _ hxy => ?_)
  · exact Finset.mem_filter.2 ⟨hA x hx, Finset.mem_insert_self _ _⟩
  · have hxy' : ({u, x} : Finset V) = {u, y} := hxy
    have hux : u ≠ x := ne_of_pair_mem hG (hA x hx)
    have hx' : x ∈ ({u, y} : Finset V) := by
      rw [← hxy']
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
    rcases Finset.mem_insert.1 hx' with h | h
    · exact absurd h.symm hux
    · exact Finset.mem_singleton.1 h

/-- The degree bookkeeping of the swap that removes the edge $\{x, y\}$ and adds the edges
$\{v, x\}$ and $\{v, y\}$: when $d_F(v) + 2 \le f(v)$ and $d_F \le f$, the new degrees stay at
most $f$. -/
private theorem degree_swap_le {F : Finset (Finset V)} {f : V → ℕ} {v x y : V}
    (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) (hF : ∀ w, degree F w ≤ f w)
    (hv : degree F v + 2 ≤ f v) (h0 : ({x, y} : Finset V) ∈ F)
    (h1 : ({v, y} : Finset V) ∉ F.erase {x, y})
    (h2 : ({v, x} : Finset V) ∉ insert {v, y} (F.erase {x, y})) (w : V) :
    degree (insert {v, x} (insert {v, y} (F.erase {x, y}))) w ≤ f w := by
  have e1 := degree_erase_add h0 w
  have e2 := hF w
  rw [degree_insert h2, degree_insert h1]
  by_cases hwv : w = v
  · rw [hwv] at e1 ⊢
    simp only [show v ∉ ({x, y} : Finset V) by simp [hvx, hvy], ↓reduceIte] at e1
    simp only [show v ∈ ({v, y} : Finset V) by simp, show v ∈ ({v, x} : Finset V) by simp,
      ↓reduceIte]
    omega
  · by_cases hwx : w = x
    · rw [hwx] at e1 e2 ⊢
      simp only [show x ∈ ({x, y} : Finset V) by simp, ↓reduceIte] at e1
      simp only [show x ∉ ({v, y} : Finset V) by simp [Ne.symm hvx, hxy],
        show x ∈ ({v, x} : Finset V) by simp, ↓reduceIte]
      omega
    · by_cases hwy : w = y
      · rw [hwy] at e1 e2 ⊢
        simp only [show y ∈ ({x, y} : Finset V) by simp, ↓reduceIte] at e1
        simp only [show y ∈ ({v, y} : Finset V) by simp,
          show y ∉ ({v, x} : Finset V) by simp [Ne.symm hvy, Ne.symm hxy], ↓reduceIte]
        omega
      · simp only [show w ∉ ({x, y} : Finset V) by simp [hwx, hwy], ↓reduceIte] at e1
        simp only [show w ∉ ({v, y} : Finset V) by simp [hwv, hwy],
          show w ∉ ({v, x} : Finset V) by simp [hwv, hwx], ↓reduceIte]
        omega

section Fintype

variable [Fintype V]

/-- **Factors with a window of one under a local weight condition.** Let $V$ be a finite set, let
$G$ be a graph on $V$, given as a set of two-element subsets of $V$, and let
$f : V \to \mathbb{N}$. For a set $H$ of subsets of $V$, write $d_H(v)$ for the number of members
of $H$ containing $v$. Suppose that for every vertex $u$ and every set $A \subseteq V$ such that
$\{u, x\} \in G$ for all $x \in A$ and $d_G(u) + 2 \le |A| + f(u)$,

$$\sum_{b \in V \setminus (A \cup \{u\})} f(b) < \sum_{x \in A} f(x).$$

Then $G$ has a subgraph $F \subseteq G$ with $d_F(v) \le f(v) \le d_F(v) + 1$ for every vertex
$v$, that is, an $(f - 1, f)$-factor.

The proof takes a largest $F \subseteq G$ with $d_F \le f$. A vertex $u$ with
$d_F(u) \le f(u) - 2$ would make every non-$F$ neighbour $x$ of $u$ saturated, with all its
$F$-neighbours outside $A \cup \{u\}$ ($A$ the non-$F$ neighbours of $u$); counting the $F$-edges
leaving $A$ contradicts the hypothesis. The result and its proof are derived here. -/
theorem exists_factor_of_forall_sum_lt (G : Finset (Finset V)) (hG : ∀ e ∈ G, e.card = 2)
    (f : V → ℕ)
    (h : ∀ (u : V) (A : Finset V), (∀ x ∈ A, ({u, x} : Finset V) ∈ G) →
      degree G u + 2 ≤ A.card + f u →
      ∑ b ∈ Finset.univ \ insert u A, f b < ∑ x ∈ A, f x) :
    ∃ F ⊆ G, ∀ v, degree F v ≤ f v ∧ f v ≤ degree F v + 1 := by
  obtain ⟨F, hFS, hmax⟩ := (G.powerset.filter fun F => ∀ v, degree F v ≤ f v).exists_max_image
    Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, fun v => by simp [degree]⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hFS
  obtain ⟨hFG, hFf⟩ := hFS
  have hmax' : ∀ F' ⊆ G, (∀ v, degree F' v ≤ f v) → F'.card ≤ F.card := fun F' h1 h2 =>
    hmax F' (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h1, h2⟩)
  refine ⟨F, hFG, fun v => ⟨hFf v, ?_⟩⟩
  by_contra hv
  rw [not_le] at hv
  -- `A`: the vertices joined to `v` by an edge of `G` that is not in `F`.
  let A : Finset V := Finset.univ.filter fun x => ({v, x} : Finset V) ∈ G ∧ ({v, x} : Finset V) ∉ F
  have hAG : ∀ x ∈ A, ({v, x} : Finset V) ∈ G := fun x hx => (Finset.mem_filter.1 hx).2.1
  have hAF : ∀ x ∈ A, ({v, x} : Finset V) ∉ F := fun x hx => (Finset.mem_filter.1 hx).2.2
  have hmemA : ∀ x, ({v, x} : Finset V) ∈ G → ({v, x} : Finset V) ∉ F → x ∈ A :=
    fun x h1 h2 => Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩
  have hdegG : degree G v ≤ degree F v + A.card := by
    have hsub : G.filter (fun e => v ∈ e) ⊆
        F.filter (fun e => v ∈ e) ∪ A.image (fun x => ({v, x} : Finset V)) := by
      intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨y, -, rfl⟩ := exists_eq_pair_of_card_eq_two (hG e he.1) he.2
      by_cases hyF : ({v, y} : Finset V) ∈ F
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hyF, Finset.mem_insert_self _ _⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨y, hmemA y he.1 hyF, rfl⟩)
    calc degree G v
        ≤ (F.filter (fun e => v ∈ e) ∪ A.image (fun x => ({v, x} : Finset V))).card :=
          Finset.card_le_card hsub
      _ ≤ (F.filter (fun e => v ∈ e)).card + (A.image (fun x => ({v, x} : Finset V))).card :=
          Finset.card_union_le _ _
      _ ≤ degree F v + A.card := Nat.add_le_add_left Finset.card_image_le _
  have hsum := h v A hAG (by omega)
  -- Every vertex of `A` is saturated, otherwise the edge to `v` could be added.
  have hsat : ∀ x ∈ A, degree F x = f x := by
    intro x hx
    refine le_antisymm (hFf x) ?_
    by_contra hlt
    rw [not_le] at hlt
    have hle := hmax' (insert {v, x} F) (Finset.insert_subset (hAG x hx) hFG) (fun w => by
      rw [degree_insert (hAF x hx)]
      split_ifs with hw
      · rcases Finset.mem_insert.1 hw with rfl | hw
        · omega
        · rw [Finset.mem_singleton] at hw
          subst hw
          omega
      · simpa using hFf w)
    rw [Finset.card_insert_of_notMem (hAF x hx)] at hle
    omega
  -- No edge of `F` joins two vertices of `A`, otherwise a swap would enlarge `F`.
  have hswap : ∀ x ∈ A, ∀ y ∈ A, ({x, y} : Finset V) ∉ F := by
    intro x hx y hy hxy
    have hvx : v ≠ x := ne_of_pair_mem hG (hAG x hx)
    have hvy : v ≠ y := ne_of_pair_mem hG (hAG y hy)
    have hxy' : x ≠ y := ne_of_pair_mem hG (hFG hxy)
    have hne : ({v, x} : Finset V) ≠ {v, y} := by
      intro hpair
      apply hxy'
      have hx' : x ∈ ({v, y} : Finset V) := by
        rw [← hpair]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
      rcases Finset.mem_insert.1 hx' with h' | h'
      · exact absurd h'.symm hvx
      · exact Finset.mem_singleton.1 h'
    have hy₀ : ({v, y} : Finset V) ∉ F.erase {x, y} :=
      fun h' => hAF y hy (Finset.mem_of_mem_erase h')
    have hx₁ : ({v, x} : Finset V) ∉ insert {v, y} (F.erase {x, y}) := by
      rw [Finset.mem_insert, not_or]
      exact ⟨hne, fun h' => hAF x hx (Finset.mem_of_mem_erase h')⟩
    have hle := hmax' (insert {v, x} (insert {v, y} (F.erase {x, y})))
      (Finset.insert_subset (hAG x hx)
        (Finset.insert_subset (hAG y hy) ((Finset.erase_subset _ _).trans hFG)))
      (degree_swap_le hvx hvy hxy' hFf (by omega) hxy hy₀ hx₁)
    rw [Finset.card_insert_of_notMem hx₁, Finset.card_insert_of_notMem hy₀,
      Finset.card_erase_of_mem hxy] at hle
    have : 0 < F.card := Finset.card_pos.2 ⟨_, hxy⟩
    omega
  -- Double counting the edges of `F` leaving `A`.
  have hcount : ∑ x ∈ A, degree F x ≤ ∑ b ∈ Finset.univ \ insert v A, degree F b := by
    have key : ∀ T : Finset V, ∑ x ∈ T, degree F x = ∑ e ∈ F, (T.filter (· ∈ e)).card := by
      intro T
      unfold degree
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [key, key]
    refine Finset.sum_le_sum fun e he => ?_
    by_cases hA : (A.filter (· ∈ e)).Nonempty
    · obtain ⟨x, hx⟩ := hA
      rw [Finset.mem_filter] at hx
      obtain ⟨y, -, rfl⟩ := exists_eq_pair_of_card_eq_two (hG e (hFG he)) hx.2
      have hyA : y ∉ A := fun hyA => hswap x hx.1 y hyA he
      have hyv : y ≠ v := by
        rintro rfl
        exact hAF x hx.1 (by rw [Finset.pair_comm]; exact he)
      have h1 : (A.filter (· ∈ ({x, y} : Finset V))).card ≤ 1 := by
        refine Finset.card_le_one.2 fun a ha b hb => ?_
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha hb
        obtain ⟨haA, ha⟩ := ha
        obtain ⟨hbA, hb⟩ := hb
        rcases ha with rfl | rfl
        · rcases hb with rfl | rfl
          · rfl
          · exact absurd hbA hyA
        · exact absurd haA hyA
      have h2 : 0 < ((Finset.univ \ insert v A).filter (· ∈ ({x, y} : Finset V))).card :=
        Finset.card_pos.2 ⟨y, by simp [hyA, hyv]⟩
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.1 hA]
      simp
  have hle : ∑ x ∈ A, f x ≤ ∑ b ∈ Finset.univ \ insert v A, f b :=
    calc ∑ x ∈ A, f x = ∑ x ∈ A, degree F x := Finset.sum_congr rfl fun x hx => (hsat x hx).symm
      _ ≤ ∑ b ∈ Finset.univ \ insert v A, degree F b := hcount
      _ ≤ ∑ b ∈ Finset.univ \ insert v A, f b := Finset.sum_le_sum fun b _ => hFf b
  omega

end Fintype

/-- **Factors with a window of one in dense graphs.** Let $V$ be a finite set, let $n$ be a natural
number, and let $G$ be a graph on $V$, given as a set of two-element subsets of $V$, all of whose
edges lie in a set $W \subseteq V$ with $|W| \le n$. Write $d_H(v)$ for the number of members of $H$
containing $v$. Let $\rho$ be a real number with $0 < \rho \le 1/45$, suppose
$d_G(w) \ge (1 - 3\rho) n$ for every $w \in W$, and let $f : V \to \mathbb{N}$ satisfy
$\rho n / 4 \le f(w) \le 2 \rho n$ for every $w \in W$. Then $G$ has a subgraph $F \subseteq G$ with
$d_F(w) \le f(w) \le d_F(w) + 1$ for every $w \in W$.

Kang, Kelly, Kühn, Methuku and Osthus obtain this, in Claim 1 of their proof of Lemma 10.4, from
Lovász's $(g, f)$-factor theorem with $g = f - 1$. It is derived here instead from the local
weight condition for factors with a window of one.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Claim 1 in the proof of Lemma 10.4)][kang2023efl]. -/
theorem exists_factor_of_minDegree [Finite V] {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 45)
    (G : Finset (Finset V)) (hG : ∀ e ∈ G, e.card = 2) (W : Finset V)
    (hGW : ∀ e ∈ G, e ⊆ W) (hWn : W.card ≤ n)
    (hdeg : ∀ w ∈ W, (1 - 3 * ρ) * n ≤ degree G w) (f : V → ℕ)
    (hf : ∀ w ∈ W, ρ * n / 4 ≤ f w ∧ (f w : ℝ) ≤ 2 * ρ * n) :
    ∃ F ⊆ G, ∀ w ∈ W, degree F w ≤ f w ∧ f w ≤ degree F w + 1 := by
  have := Fintype.ofFinite V
  obtain ⟨F, hFG, hF⟩ := exists_factor_of_forall_sum_lt G hG
    (fun w => if w ∈ W then f w else 0) (by
      intro u A hA hcard
      have hAu : A.card ≤ degree G u := card_le_degree hG hA
      have huW : u ∈ W := by
        by_contra huW
        simp only [huW, ↓reduceIte] at hcard
        omega
      simp only [huW, ↓reduceIte] at hcard
      have hAW : A ⊆ W := fun x hx =>
        hGW _ (hA x hx) (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
      have huA : u ∉ A := fun huA => ne_of_pair_mem hG (hA u huA) rfl
      have hS : insert u A ⊆ W := Finset.insert_subset huW hAW
      have hsumB : ∑ b ∈ Finset.univ \ insert u A, (if b ∈ W then f b else 0) =
          ∑ b ∈ W \ insert u A, f b := by
        rw [← Finset.sum_subset (s₁ := W \ insert u A)
          (fun b hb => Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (Finset.mem_sdiff.1 hb).2⟩)
          (fun b hb hb' => by
            have hbW : b ∉ W := fun hbW => hb' (Finset.mem_sdiff.2 ⟨hbW, (Finset.mem_sdiff.1 hb).2⟩)
            simp only [hbW, ↓reduceIte])]
        exact Finset.sum_congr rfl fun b hb => by simp only [(Finset.mem_sdiff.1 hb).1, ↓reduceIte]
      have hsumA : ∑ x ∈ A, (if x ∈ W then f x else 0) = ∑ x ∈ A, f x :=
        Finset.sum_congr rfl fun x hx => by simp only [hAW hx, ↓reduceIte]
      rw [hsumB, hsumA]
      have hc : (W \ insert u A).card + (A.card + 1) ≤ n := by
        have := Finset.card_sdiff_add_card_eq_card hS
        rw [Finset.card_insert_of_notMem huA] at this
        omega
      have hfu := (hf u huW).2
      have hdu := hdeg u huW
      have hB : (∑ b ∈ W \ insert u A, f b : ℝ) ≤ (W \ insert u A).card * (2 * ρ * n) := by
        have := Finset.sum_le_card_nsmul (W \ insert u A) (fun b => (f b : ℝ)) (2 * ρ * n)
          (fun b hb => (hf b (Finset.mem_sdiff.1 hb).1).2)
        simpa [nsmul_eq_mul] using this
      have hAs : (A.card : ℝ) * (ρ * n / 4) ≤ ∑ x ∈ A, (f x : ℝ) := by
        have := Finset.card_nsmul_le_sum A (fun x => (f x : ℝ)) (ρ * n / 4)
          (fun x hx => (hf x (hAW hx)).1)
        simpa [nsmul_eq_mul] using this
      have hcR : ((W \ insert u A).card : ℝ) + (A.card + 1) ≤ n := by exact_mod_cast hc
      have hcardR : (degree G u : ℝ) + 2 ≤ A.card + f u := by exact_mod_cast hcard
      have hn : (0 : ℝ) < n := by
        have : 0 < W.card := Finset.card_pos.2 ⟨u, huW⟩
        exact_mod_cast this.trans_le hWn
      have ht : 0 < ρ * n := mul_pos hρ hn
      have htn : ρ * n ≤ 1 / 45 * n := mul_le_mul_of_nonneg_right hρ' hn.le
      have hgap : 0 < (A.card : ℝ) - 8 * (W \ insert u A).card := by nlinarith
      have hlt : ((W \ insert u A).card : ℝ) * (2 * ρ * n) < A.card * (ρ * n / 4) := by
        nlinarith [mul_pos hgap ht]
      have hfin : ((∑ b ∈ W \ insert u A, f b : ℕ) : ℝ) < ((∑ x ∈ A, f x : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hfin)
  refine ⟨F, hFG, fun w hw => ?_⟩
  have := hF w
  simp only [hw, ↓reduceIte] at this
  exact this

end MathlibExt.Combinatorics.LinearHypergraph
