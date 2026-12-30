/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Minimum degree of triangle-Ramsey-minimal graphs

`AIM-COMBINATORICS-0060` (AIM Graph Ramsey theory, Ramsey minimal
graphs, item 13): `s_r(3) = Θ(r² log r)` as `r → ∞`, where `s_r(3)`
is the least minimum degree of an `r`-Ramsey-minimal graph for the
triangle.
UnsolvedMath record `AIM-COMBINATORICS-0060`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Combinatorics.TriangleRamseyMinimal.Partite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Minimal

@[expose] public section

namespace MathlibExt.Combinatorics.TriangleRamseyMinimalThetaWanted

/-- **Ramsey graphs for the triangle.** A graph $G$ on the vertex set $\{0, \dots, n - 1\}$ is
$r$-Ramsey for the triangle when every colouring $c$ of the ordered pairs of vertices with $r$
colours that is symmetric ($c(a, b) = c(b, a)$) admits three distinct vertices $u, v, w$ that form
a triangle in $G$ with $c(u, v) = c(v, w) = c(w, u)$.

For $r \ge 1$ this says that every colouring of the edges of $G$ with $r$ colours has a
monochromatic triangle.

Source: [AIM-COMBINATORICS-0060], `aim-combinatorics-notes.json notes[59]`, Source item 13,
Section Ramsey minimal graphs, Workshop Graph Ramsey theory. -/
def IsTriangleRamsey (n : ℕ) (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  ∀ c : Fin n → Fin n → Fin r,
    (∀ a : Fin n, ∀ b : Fin n, c a b = c b a) →
      ∃ u : Fin n, ∃ v : Fin n, ∃ w : Fin n,
        u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ G.Adj u v ∧ G.Adj v w ∧ G.Adj w u ∧
          c u v = c v w ∧ c v w = c w u

/-- **Ramsey property for the triangle after deleting a vertex.** Let $G$ be a graph on the vertex
set $\{0, \dots, n - 1\}$, $r$ a natural number and $x$ a vertex. The property holds when every
colouring $c$ of the ordered pairs of vertices with $r$ colours that is symmetric
($c(a, b) = c(b, a)$) admits three distinct vertices $u, v, w$, all different from $x$, that form a
triangle in $G$ with $c(u, v) = c(v, w) = c(w, u)$.

Source: [AIM-COMBINATORICS-0060], `aim-combinatorics-notes.json notes[59]`, Source item 13,
Section Ramsey minimal graphs, Workshop Graph Ramsey theory. -/
def IsTriangleRamseyDeleteVertex (n : ℕ) (G : SimpleGraph (Fin n)) (r : ℕ)
    (x : Fin n) : Prop :=
  ∀ c : Fin n → Fin n → Fin r,
    (∀ a : Fin n, ∀ b : Fin n, c a b = c b a) →
      ∃ u : Fin n, ∃ v : Fin n, ∃ w : Fin n,
        u ≠ x ∧ v ≠ x ∧ w ≠ x ∧
          u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ G.Adj u v ∧ G.Adj v w ∧ G.Adj w u ∧
          c u v = c v w ∧ c v w = c w u

/-- **Ramsey-minimal graphs for the triangle.** A graph $G$ on the vertex set $\{0, \dots, n - 1\}$
is $r$-Ramsey-minimal for the triangle when $G$ is $r$-Ramsey for the triangle, no proper spanning
subgraph of $G$ (a graph on the same vertices whose edges are edges of $G$, missing at least one
of them) is $r$-Ramsey for the triangle, and for every vertex $x$ it is false that every symmetric
colouring of the ordered pairs of vertices with $r$ colours admits a triangle of $G$ avoiding $x$
whose three edges have the same colour.

Given the first two conditions, the last one says exactly that $G$ has no isolated vertices.

Source: [AIM-COMBINATORICS-0060], `aim-combinatorics-notes.json notes[59]`, Source item 13,
Section Ramsey minimal graphs, Workshop Graph Ramsey theory. -/
def IsRamseyMinimal (n : ℕ) (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  IsTriangleRamsey n G r ∧
    (∀ H : SimpleGraph (Fin n),
      (∀ u : Fin n, ∀ v : Fin n, H.Adj u v → G.Adj u v) →
        (∃ u : Fin n, ∃ v : Fin n, G.Adj u v ∧ ¬ H.Adj u v) →
          ¬ IsTriangleRamsey n H r) ∧
    ∀ x : Fin n, ¬ IsTriangleRamseyDeleteVertex n G r x

/-- **Minimum degree of a finite graph.** A graph $G$ on the vertex set $\{0, \dots, n - 1\}$ has
minimum degree $d$ when every vertex of $G$ has at least $d$ neighbours and some vertex of $G$ has
exactly $d$ neighbours; in particular $n \ge 1$.

Source: [AIM-COMBINATORICS-0060], `aim-combinatorics-notes.json notes[59]`, Source item 13,
Section Ramsey minimal graphs, Workshop Graph Ramsey theory. -/
def HasMinDegree (n : ℕ) (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  (∀ v : Fin n, d ≤ Set.ncard { w : Fin n | G.Adj v w }) ∧
    ∃ v : Fin n, Set.ncard { w : Fin n | G.Adj v w } = d

/-- **Least minimum degree of Ramsey-minimal graphs for the triangle.** For a natural number $r$,
$s_r(K_3)$ is the least natural number $d$ such that, for some $n$, some graph on the vertex set
$\{0, \dots, n - 1\}$ is $r$-Ramsey-minimal for the triangle and has minimum degree $d$; if no
such graph exists, $s_r(K_3) = 0$.

Source: [AIM-COMBINATORICS-0060], `aim-combinatorics-notes.json notes[59]`, Source item 13,
Section Ramsey minimal graphs, Workshop Graph Ramsey theory, Conjecture
`$s_r(3) = \Theta(r^2 \log r)$`. -/
noncomputable def sRamsey (r : ℕ) : ℕ := by
  classical
  exact if h : ∃ d : ℕ, ∃ n : ℕ, ∃ G : SimpleGraph (Fin n),
      IsRamseyMinimal n G r ∧ HasMinDegree n G d then Nat.find h else 0

/-- **Minimum-degree conjecture for minimal Ramsey graphs of the triangle.** The statement that
$s_r(K_3) = \Theta(r^2 \log r)$ as the natural number $r$ tends to infinity, where $s_r(K_3)$ is
the least minimum degree of a graph that is $r$-Ramsey-minimal for the triangle ($0$ if there is
none) and $\log$ is the natural logarithm: there are constants $c, C > 0$ such that
$c \, r^2 \log r \le s_r(K_3) \le C \, r^2 \log r$ for all sufficiently large $r$.

Source: [AIM-COMBINATORICS-0060], `aim-combinatorics-notes.json notes[59]`, Source item 13,
Section Ramsey minimal graphs, Workshop Graph Ramsey theory, Canonical tag conjecture. -/
def conjecture : Prop :=
  Asymptotics.IsTheta Filter.atTop
    (fun r : ℕ => (sRamsey r : ℝ))
    (fun r : ℕ => (r : ℝ) ^ 2 * Real.log (r : ℝ))
variable {r n : ℕ} {W : Type}

private theorem delete_ramsey (hr : 0 < r) {G : SimpleGraph (Fin (n + 1))}
    (x : Fin (n + 1)) (h : IsTriangleRamseyDeleteVertex _ G r x) :
    IsTriangleRamsey n (G.comap x.succAbove) r := by
  intro c hc
  let p : Fin (n + 1) → Option (Fin n) := x.insertNth (α := fun _ ↦ Option (Fin n)) none some
  let C (a b : Fin (n + 1)) := match p a, p b with
    | some i, some j => c i j
    | _, _ => ⟨0, hr⟩
  have hs (a b) : C a b = C b a := by
    unfold C
    cases p a <;> cases p b <;> simp [hc]
  obtain ⟨a, b, d, ha, hb, hd, _, _, _, e, f, g, h1, h2⟩ := h C hs
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq ha
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hb
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hd
  have E : (G.comap x.succAbove).Adj i j := e
  have F : (G.comap x.succAbove).Adj j k := f
  have H : (G.comap x.succAbove).Adj k i := g
  exact ⟨i, j, k, E.ne, F.ne, H.ne, E, F, H, by simpa [C, p] using h1,
    by simpa [C, p] using h2⟩

-- First minimize the number of vertices of a Ramsey subgraph. Among graphs
-- on this support use minimality in the spanning-subgraph order.
private theorem extract_minimal (hr : 0 < r) [Finite W] (H : SimpleGraph W)
    (h : ∀ c : W → W → Fin r, (∀ a b, c a b = c b a) →
      ∃ x y z, H.Adj x y ∧ H.Adj y z ∧ H.Adj z x ∧ c x y = c y z ∧ c y z = c z x) :
    ∃ (n : ℕ) (f : Fin n ↪ W) (G : SimpleGraph (Fin n)) (d : ℕ),
      G ≤ H.comap f ∧ IsRamseyMinimal n G r ∧ HasMinDegree n G d := by
  classical
  let := Fintype.ofFinite W
  let P (n : ℕ) := ∃ (f : Fin n ↪ W) (G : SimpleGraph (Fin n)),
    G ≤ H.comap f ∧ IsTriangleRamsey n G r
  have hex : ∃ n, P n := by
    let e := Fintype.equivFin W
    refine ⟨_, e.symm.toEmbedding, H.comap e.symm, le_rfl, ?_⟩
    intro c hc
    obtain ⟨x, y, z, h1, h2, h3, h4, h5⟩ :=
      h (fun a b ↦ c (e a) (e b)) (fun a b ↦ hc _ _)
    exact ⟨e x, e y, e z, e.injective.ne h1.ne, e.injective.ne h2.ne, e.injective.ne h3.ne,
      by simpa using h1, by simpa using h2, by simpa using h3, h4, h5⟩
  let n := Nat.find hex
  obtain ⟨f, G₀, hG₀, hR₀⟩ := (Nat.find_spec hex : P n)
  let S := {G : SimpleGraph (Fin n) | G ≤ H.comap f ∧ IsTriangleRamsey n G r}
  obtain ⟨G, hG⟩ := (Set.toFinite S).exists_minimal ⟨G₀, hG₀, hR₀⟩
  obtain ⟨hsub, hR⟩ := hG.1
  obtain ⟨u, _⟩ := hR (fun _ _ ↦ ⟨0, hr⟩) (fun _ _ ↦ rfl)
  let deg (v : Fin n) := Set.ncard {w | G.Adj v w}
  obtain ⟨v, _, hv⟩ := Finset.exists_min_image Finset.univ deg ⟨u, Finset.mem_univ u⟩
  refine ⟨n, f, G, deg v, hsub, ⟨hR, ?_, ?_⟩, fun w ↦ hv w (Finset.mem_univ _), v, rfl⟩
  · rintro J hJ ⟨a, b, hab, hn⟩ hJR
    have hj : J ≤ G := SimpleGraph.le_iff_adj.mpr hJ
    exact hn ((hG.2 ⟨hj.trans hsub, hJR⟩ hj) hab)
  · have hn : ∀ m < n, ¬ P m := fun _ h ↦ Nat.find_min hex h
    suffices ∀ (m : ℕ) (j : Fin m ↪ W) (K : SimpleGraph (Fin m)),
        K ≤ H.comap j → (∀ l < m, ¬ P l) → ∀ x, ¬ IsTriangleRamseyDeleteVertex m K r x from
      this n f G hsub hn
    rintro (_ | m) j K hk ht x hx
    · exact Fin.elim0 x
    exact ht m (Nat.lt_succ_self _) ⟨x.succAboveEmb.trans j, K.comap x.succAbove,
      fun _ _ h ↦ hk h, delete_ramsey hr x hx⟩

/-- For every positive number of colors a triangle-Ramsey-minimal graph with
an attained minimum degree exists. -/
theorem exists_minimal (hr : 0 < r) : ∃ d n G, IsRamseyMinimal n G r ∧ HasMinDegree n G d := by
  let := Fin.pos_iff_nonempty.mp hr
  obtain ⟨N, hN⟩ := TriangleRamseyMinimal.homogeneous_pairs (Fin 3) (Fin r)
  have h (c : Fin N → Fin N → Fin r) (hs : ∀ a b, c a b = c b a) :
      ∃ x y z, (⊤ : SimpleGraph (Fin N)).Adj x y ∧ (⊤ : SimpleGraph (Fin N)).Adj y z ∧
        (⊤ : SimpleGraph (Fin N)).Adj z x ∧ c x y = c y z ∧ c y z = c z x := by
    classical
    have aux (S : Finset (Fin N)) : ∃ d, ∀ x y, x ≠ y → ({x, y} : Finset _) = S → c x y = d := by
      by_cases he : ∃ a b, a ≠ b ∧ ({a, b} : Finset _) = S
      · obtain ⟨a, b, _, rfl⟩ := he
        refine ⟨c a b, fun x y hn hp ↦ ?_⟩
        have hx : x ∈ ({a, b} : Finset _) := by rw [← hp]; simp
        have hy : y ∈ ({a, b} : Finset _) := by rw [← hp]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        grind
      · exact ⟨⟨0, hr⟩, fun a b hn heq ↦ (he ⟨a, b, hn, heq⟩).elim⟩
    choose χ hχ using aux
    obtain ⟨f, d, hf⟩ := hN χ
    have he (a b) (hn : a ≠ b) : c (f a) (f b) = d :=
      (hχ _ _ _ (f.injective.ne hn) rfl).trans (hf _ _ hn)
    refine ⟨f 0, f 1, f 2, ?_, ?_, ?_, ?_, ?_⟩
    · exact (SimpleGraph.top_adj _ _).mpr (f.injective.ne (by decide))
    · exact (SimpleGraph.top_adj _ _).mpr (f.injective.ne (by decide))
    · exact (SimpleGraph.top_adj _ _).mpr (f.injective.ne (by decide))
    · exact (he _ _ (by decide)).trans (he _ _ (by decide)).symm
    · exact (he _ _ (by decide)).trans (he _ _ (by decide)).symm
  obtain ⟨n, _, G, d, _, hm, hd⟩ := extract_minimal hr ⊤ h
  exact ⟨d, n, G, hm, hd⟩

/-- For positive `r`, the degree `sRamsey r` is realized by a minimal graph. -/
theorem sRamsey_spec (hr : 0 < r) :
    ∃ n G, IsRamseyMinimal n G r ∧ HasMinDegree n G (sRamsey r) := by
  classical
  have he := exists_minimal hr
  unfold sRamsey
  rw [dite_eq_left he]
  exact Nat.find_spec he

variable {V : Type}

-- The added vertices are indexed by all embeddings of the original vertices.
-- In particular the required one is present before the coloring is given.
private def cone (V : Type) (Q : TriangleRamseyMinimal.Pattern W (Fin r)) :
    SimpleGraph (W ⊕ (V ↪ W)) where
  Adj a b := match a, b with
    | .inl x, .inl y => ∃ c, Q.edge x y c
    | .inl x, .inr f | .inr f, .inl x => x ∈ Set.range f
    | .inr _, .inr _ => False
  symm := ⟨by
    intro a b h
    cases a <;> cases b <;> try exact h
    obtain ⟨c, e⟩ := h
    exact ⟨c, Q.symm e⟩⟩
  loopless := ⟨by
    intro a h
    cases a with
    | inl x =>
      obtain ⟨_, e⟩ := h
      exact Q.ne e rfl
    | inr _ => exact h⟩

private theorem avoids (hr : 0 < r) (Q : TriangleRamseyMinimal.Pattern W (Fin r)) :
    ∃ χ : W → W → Fin r, (∀ x y, χ x y = χ y x) ∧
      ∀ x y c, Q.edge x y c → χ x y = c := by
  classical
  let χ (x y : W) := if h : ∃ c, Q.edge x y c then h.choose else (⟨0, hr⟩ : Fin r)
  have he (x y c) (h : Q.edge x y c) : χ x y = c := by
    have hu : ∃ d, Q.edge x y d := ⟨c, h⟩
    rw [show χ x y = hu.choose by simp [χ, hu]]
    exact Q.unique hu.choose_spec h
  refine ⟨χ, fun x y ↦ ?_, he⟩
  by_cases h : ∃ d, Q.edge x y d
  · obtain ⟨d, hd⟩ := h
    exact (he x y d hd).trans (he y x d (Q.symm hd)).symm
  · have h' : ¬ ∃ d, Q.edge y x d := fun ⟨d, hd⟩ ↦ h ⟨d, Q.symm hd⟩
    simp [χ, h, h']

private theorem contains_apex (hr : 0 < r) (Q : TriangleRamseyMinimal.Pattern W (Fin r))
    {j : Fin n ↪ W ⊕ (V ↪ W)} {G : SimpleGraph (Fin n)}
    (hj : G ≤ (cone V Q).comap j) (hG : IsTriangleRamsey n G r) :
    ∃ x f, j x = Sum.inr f := by
  by_contra! hn
  have hall (v : Fin n) : ∃ y, j v = Sum.inl y := by
    cases he : j v with
    | inl y => exact ⟨y, rfl⟩
    | inr f => exact (hn v f he).elim
  choose g hg using hall
  obtain ⟨χ, hs, he⟩ := avoids hr Q
  have edge (x y) (e : G.Adj x y) : Q.edge (g x) (g y) (χ (g x) (g y)) := by
    have h : (cone V Q).Adj (j x) (j y) := hj e
    rw [hg, hg] at h
    obtain ⟨c, hc⟩ := h
    rwa [he _ _ c hc]
  obtain ⟨x, y, z, _, _, _, a, b, c, h1, h2⟩ :=
    hG (fun x y ↦ χ (g x) (g y)) (fun x y ↦ hs _ _)
  have hxy := edge _ _ a
  have hyz := edge _ _ b
  rw [h1, h2] at hxy
  rw [h2] at hyz
  exact Q.avoid hxy hyz (edge _ _ c)

/-- Suppose a finite pattern with `r > 0` labels has the following property.
Every assignment of labels to its vertices gives an edge bearing the label of
both its endpoints. Then `sRamsey r` is at most the number of vertices. -/
theorem sRamsey_le_of_pattern [Finite V] (hr : 0 < r)
    (P : TriangleRamseyMinimal.Pattern V (Fin r))
    (hP : ∀ c : V → Fin r, ∃ x y, P.edge x y (c x) ∧ c x = c y) :
    sRamsey r ≤ Nat.card V := by
  classical
  let := Fin.pos_iff_nonempty.mp hr
  obtain ⟨W, hw, Q, hQ⟩ := P.rigid
  let H := cone V Q
  have h (χ : W ⊕ (V ↪ W) → W ⊕ (V ↪ W) → Fin r) (hs : ∀ a b, χ a b = χ b a) :
      ∃ x y z, H.Adj x y ∧ H.Adj y z ∧ H.Adj z x ∧ χ x y = χ y z ∧ χ y z = χ z x := by
    by_contra hn
    obtain ⟨f, σ, hf, hσ⟩ := hQ (fun x y ↦ χ (.inl x) (.inl y))
      (fun _ _ ↦ hs _ _) (fun x y z a b c e g l h1 h2 ↦ hn
        ⟨.inl x, .inl y, .inl z, ⟨a, e⟩, ⟨b, g⟩, ⟨c, l⟩, h1, h2⟩)
    let C (x : V) := χ (.inr f) (.inl (f x))
    obtain ⟨x, y, he, hc⟩ := hP (fun x ↦ σ.symm (C x))
    have he' : χ (.inl (f x)) (.inl (f y)) = C x := (hσ x y _ he).trans (σ.apply_symm_apply _)
    exact hn ⟨.inr f, .inl (f x), .inl (f y), ⟨x, rfl⟩, ⟨_, (hf _ _ _).mpr he⟩, ⟨y, rfl⟩,
      he'.symm, he'.trans ((σ.symm.injective hc).trans (hs _ _))⟩
  obtain ⟨m, j, G, d, hj, hm, hd⟩ := extract_minimal hr H h
  obtain ⟨x, f, hx⟩ := contains_apex hr Q hj hm.1
  let g : V → W ⊕ (V ↪ W) := fun v ↦ Sum.inl (f v)
  have he : Set.ncard {y | G.Adj x y} ≤ (Set.range g).ncard := by
    apply Set.ncard_le_ncard_of_injOn j _ j.injective.injOn
    intro y hy
    have e : H.Adj (j x) (j y) := hj hy
    rw [hx] at e
    cases hv : j y with
    | inl a =>
      rw [hv] at e
      obtain ⟨v, rfl⟩ := e
      exact ⟨v, rfl⟩
    | inr a => rw [hv] at e; exact False.elim e
  have hd' := (hd.1 x).trans he
  rw [Set.ncard_range_of_injective (f := g) (Sum.inl_injective.comp f.injective)] at hd'
  unfold sRamsey
  rw [dite_eq_left (exists_minimal hr)]
  exact (Nat.find_min' _ ⟨m, G, hm, hd⟩).trans hd'

end MathlibExt.Combinatorics.TriangleRamseyMinimalThetaWanted
