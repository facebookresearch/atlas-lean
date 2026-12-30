/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LineGraphHamiltonianCircuitDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ArrayPartitionDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.DeriveFintype

/-!
# SAT reduces to HAMILTONIAN CIRCUIT on line graphs

The theorem `satDec_polyManyOneRed_lineGraphHamiltonianCircuit` gives a polynomial-time many-one
reduction from SAT, through dense CNF-SAT, to HAMILTONIAN CIRCUIT on line graphs. The root graph of
the constructed instance has a center for each clause and one further center, a closed chain of
vertices for each variable and for each center, and a path of length three from each vertex of a
chain to a center.

The construction is derived here; the credit in the docstring of the theorem is for the underlying
hardness result, not for this reduction.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianCircuit

open HamiltonianCycleUndirected
open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity Cslib.Complexity.DenseSAT Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open _root_.SimpleGraph Equiv Equiv.Perm

/-! ### Hamiltonian cycles of line graphs as cyclic permutations -/

section Cycles

variable {E V : Type}

private theorem isHamiltonian_iff_exists_perm [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (e : E ≃ V) (h : 3 ≤ Fintype.card V) :
    G.IsHamiltonian ↔ ∃ σ : Perm E, (∀ x y, σ.SameCycle x y) ∧ ∀ x, G.Adj (e x) (e (σ x)) := by
  have : Fintype E := .ofEquiv V e.symm
  rw [isHamiltonian_iff_cycleGraph_isContained h]
  generalize hN : Fintype.card V = N at h ⊢
  have : NeZero N := ⟨by omega⟩
  have next (i j : Fin N) : (j - i).val = 1 ↔ j = i + 1 := by
    rw [← sub_eq_iff_eq_add', Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  constructor
  · rintro ⟨f⟩
    let g : Fin N ≃ E := (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨f.injective, by simp [hN]⟩)).trans e.symm
    let σ : Perm E := (g.symm.trans (finRotate N)).trans g
    have step (i : Fin N) : σ (g i) = g (i + 1) := by simp [σ]
    have run (k : ℕ) (hk : k < N) : (σ ^ k) (g 0) = g ⟨k, hk⟩ := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply, ih (by omega), step]
        exact congrArg g (Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hk]))
    have orbit (x : E) : σ.SameCycle (g 0) x :=
      ⟨(g.symm x).val, by rw [zpow_natCast, run _ (g.symm x).isLt, Fin.eta, apply_symm_apply]⟩
    refine ⟨σ, fun x y => (orbit x).symm.trans (orbit y), fun x => ?_⟩
    obtain ⟨i, rfl⟩ := g.surjective x
    rw [step]
    simp only [g, Equiv.trans_apply, apply_symm_apply, Equiv.ofBijective_apply]
    exact f.toHom.map_rel (cycleGraph_adj'.mpr (.inr ((next _ _).mpr rfl)))
  · rintro ⟨σ, hσ, ha⟩
    have hc : σ.IsCycleOn (Finset.univ : Finset E) := ⟨by simp, fun x _ y _ => hσ x y⟩
    have card : (Finset.univ : Finset E).card = N := by
      rw [Finset.card_univ, Fintype.card_congr e, hN]
    obtain ⟨x⟩ : Nonempty E := Fintype.card_pos_iff.mp (by rw [← Finset.card_univ]; omega)
    let f (i : Fin N) : V := e ((σ ^ i.val) x)
    have step (i j : Fin N) (hij : (j - i).val = 1) : G.Adj (f i) (f j) := by
      have hj : (σ ^ j.val) x = σ ((σ ^ i.val) x) := by
        rw [← Perm.mul_apply, ← pow_succ', hc.pow_apply_eq_pow_apply (Finset.mem_univ x), card,
          (next i j).mp hij, Fin.val_add, Fin.val_one', Nat.ModEq, Nat.mod_mod, Nat.add_mod_mod]
      exact (hj ▸ ha _ : G.Adj (e _) (e ((σ ^ j.val) x)))
    refine ⟨⟨f, fun {i j} hij => ?_⟩, fun i j hij => ?_⟩
    · exact (cycleGraph_adj'.mp hij).elim (fun h => (step j i h).symm) (step i j)
    · have := (hc.pow_apply_eq_pow_apply (Finset.mem_univ x)).mp (e.injective hij)
      rw [card] at this
      exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this i.isLt j.isLt)

-- Let successive edges of a cyclic permutation share an endpoint, and let `F` be the indicator of
-- the edges that are entered and left at different endpoints. These edges form a closed trail: an
-- even number of them meets each vertex, and one of them joins `W` to its complement if each side
-- contains both endpoints of some edge.
private theorem exists_trail [Finite E] {ends : E → Sym2 V} {σ : Perm E}
    (hσ : ∀ x y, σ.SameCycle x y) (h : ∀ x, ∃ v, v ∈ ends x ∧ v ∈ ends (σ x)) :
    ∃ F : E → ZMod 2, (∀ v (S : Finset E), (∀ x, x ∈ S ↔ v ∈ ends x) → ∑ x ∈ S, F x = 0) ∧
      ∀ W : V → Prop, (∃ x, ∀ v ∈ ends x, W v) → (∃ x, ∀ v ∈ ends x, ¬ W v) →
        ∃ x u v, F x = 1 ∧ ends x = s(u, v) ∧ W u ∧ ¬ W v := by
  classical
  have := Fintype.ofFinite E
  choose c hc hc' using h
  let d (x : E) := c (σ.symm x)
  have hd (x : E) : d x ∈ ends x := by simpa using hc' (σ.symm x)
  refine ⟨fun x => if d x = c x then 0 else 1, fun v S hS => ?_, fun W ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  · have total (g : E → V) (hg : ∀ x, g x ∈ ends x) :
        ∑ x ∈ S, (if g x = v then 1 else 0 : ZMod 2) = ∑ x, if g x = v then 1 else 0 :=
      Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ite_eq_right fun h =>
        hx ((hS x).mpr (by rw [← h]; exact hg x))
    have split : ∀ x ∈ S, (if d x = c x then 0 else 1 : ZMod 2) =
        (if d x = v then 1 else 0) + if c x = v then 1 else 0 := by
      intro x hx
      by_cases h : d x = c x
      · simp [h, CharTwo.add_self_eq_zero]
      · have hv := (hS x).mp hx
        rw [(Sym2.mem_and_mem_iff h).mp ⟨hd x, hc x⟩, Sym2.mem_iff] at hv
        rcases hv with rfl | rfl <;> simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl split, Finset.sum_add_distrib, total d hd, total c hc,
      Equiv.sum_comp σ.symm fun x => if c x = v then (1 : ZMod 2) else 0,
      CharTwo.add_self_eq_zero]
  · by_contra! hn
    have key : SameCycle.setoid σ ≤ Setoid.ker fun x => W (c x) := by
      refine sameCycle_setoid_le_iff.mpr fun z => propext ?_
      change W (c z) ↔ W (c (σ z))
      by_cases h : c z = c (σ z)
      · rw [h]
      · have hz : d (σ z) = c z := by simp [d]
        have he := (Sym2.mem_and_mem_iff h).mp ⟨hc' z, hc (σ z)⟩
        have hF : (if d (σ z) = c (σ z) then 0 else 1 : ZMod 2) = 1 := by rw [hz, ite_eq_right h]
        exact ⟨hn _ _ _ hF he, hn _ _ _ hF (he.trans Sym2.eq_swap)⟩
    have : W (c x) = W (c y) := key (hσ x y)
    exact hy _ (hc y) (this ▸ hx _ (hc x))

-- Let `c x` be an endpoint of `σ₀ x` for each edge `x`, and suppose that the cycles of `σ₀` and the
-- fibers of `c` connect all edges. Merging cycles at common values of `c` gives a single cycle.
private theorem exists_cyclic [Finite E] {ends : E → Sym2 V} (c : E → V) (σ₀ : Perm E)
    (h₀ : ∀ x, c x ∈ ends (σ₀ x))
    (conn : ∀ S : Setoid E, (∀ x, S x (σ₀ x)) → (∀ x y, c x = c y → S x y) → ∀ x y, S x y) :
    ∃ σ : Perm E, (∀ x y, σ.SameCycle x y) ∧ ∀ x, c x ∈ ends (σ x) := by
  classical
  have := Fintype.ofFinite E
  obtain ⟨σ, ⟨hle, hσ⟩, hmin⟩ := Set.exists_min_image
    {σ : Perm E | SameCycle.setoid σ₀ ≤ SameCycle.setoid σ ∧ ∀ x, c x ∈ ends (σ x)}
    cycleQuotientCount (Set.toFinite _) ⟨σ₀, le_rfl, h₀⟩
  refine ⟨σ, conn _ (sameCycle_setoid_le_iff.mp hle) fun x y hxy => ?_, hσ⟩
  by_contra hne
  have hne' : ¬ σ.SameCycle (σ x) (σ y) := by
    rw [sameCycle_apply_left, sameCycle_apply_right]
    exact hne
  have := hmin (swap (σ x) (σ y) * σ) ⟨?_, fun z => ?_⟩
  · have := cycleQuotientCount_swap_mul_of_not_sameCycle hne'
    omega
  · rw [sameCycle_setoid_swap_mul_of_not_sameCycle hne']
    exact hle.trans le_sup_left
  · rw [Perm.mul_apply]
    by_cases hx : z = x
    · rw [hx, swap_apply_left, hxy]
      exact hσ y
    by_cases hy : z = y
    · rw [hy, swap_apply_right, ← hxy]
      exact hσ x
    rw [swap_apply_of_ne_of_ne (σ.injective.ne hx) (σ.injective.ne hy)]
    exact hσ z

end Cycles

/-! ### The root graph -/

-- Each position `p` has a foot. A chain edge joins it to the foot of the next position `s p`, and
-- a path of three edges joins it to the center `f p`.
private inductive Vertex (P Z : Type)
  | foot (p : P) | near (p : P) | far (p : P) | center (z : Z)
  deriving Fintype

private inductive Edge (P : Type)
  | chain (p : P) | first (p : P) | middle (p : P) | last (p : P)
  deriving Fintype

section Root

variable {P Z : Type} [Finite P] {s : Perm P} {f : P → Z}

private def ends (s : Perm P) (f : P → Z) : Edge P → Sym2 (Vertex P Z)
  | .chain p => s(.foot p, .foot (s p))
  | .first p => s(.foot p, .near p)
  | .middle p => s(.near p, .far p)
  | .last p => s(.far p, .center (f p))

-- The closed trail of a Hamiltonian cycle contains every path to a center, hence exactly one of the
-- two chain edges at each foot. It also has to leave the paths that end at a given center.
private theorem exists_choice (hs : ∀ p, s p ≠ p) {σ : Perm (Edge P)}
    (hσ : ∀ x y, σ.SameCycle x y) (h : ∀ x, ∃ v, v ∈ ends s f x ∧ v ∈ ends s f (σ x)) :
    ∃ D : P → Bool, (∀ p, D (s p) = !D p) ∧ ∀ z, (∃ p, f p = z) → (∃ p, f p ≠ z) →
      ∃ p, D p ∧ ¬ (f p = z ↔ f (s p) = z) := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨F, even, cut⟩ := exists_trail hσ h
  have near (p : P) : F (.first p) = F (.middle p) := by
    have := even (.near p) {.first p, .middle p}
      (by rintro (_ | _ | _ | _) <;> simp [ends, eq_comm])
    rwa [Finset.sum_pair (by simp), CharTwo.add_eq_zero] at this
  have far (p : P) : F (.middle p) = F (.last p) := by
    have := even (.far p) {.middle p, .last p}
      (by rintro (_ | _ | _ | _) <;> simp [ends, eq_comm])
    rwa [Finset.sum_pair (by simp), CharTwo.add_eq_zero] at this
  have used (p : P) : F (.first p) = 1 := by
    obtain ⟨x, u, v, hx, he, hu, hv⟩ := cut (fun v => v = .near p ∨ v = .far p)
      ⟨.middle p, by simp [ends]⟩ ⟨.chain p, by simp [ends]⟩
    cases x <;> simp only [ends, Sym2.eq_iff] at he <;> grind
  refine ⟨fun p => decide (F (.chain p) = 1), fun p => ?_, fun z ⟨p, hp⟩ ⟨q, hq⟩ => ?_⟩
  · have := even (.foot (s p)) {.chain p, .chain (s p), .first (s p)}
      (by rintro (_ | _ | _ | _) <;> simp [ends, eq_comm, or_comm])
    rw [Finset.sum_insert (by simpa using (hs p).symm), Finset.sum_pair (by simp), used] at this
    exact (by decide : ∀ a b : ZMod 2, a + (b + 1) = 0 → decide (b = 1) = !decide (a = 1)) _ _ this
  · obtain ⟨x, u, v, hx, he, hu, hv⟩ := cut
      (fun | .foot p | .near p | .far p => f p = z | .center y => y = z)
      ⟨.middle p, by simp [ends, hp]⟩ ⟨.middle q, by simp [ends, hq]⟩
    cases x with
    | chain p => exact ⟨p, by simpa using hx, by simp only [ends, Sym2.eq_iff] at he; grind⟩
    | first p | middle p | last p => simp only [ends, Sym2.eq_iff] at he; grind

-- Conversely, traverse the chain edges chosen by `D` from `p` to `s p`, and all paths. At a center,
-- the path of `p` is followed by the path of `r p`. The other chain edges are fixed.
private def nextEdge (s : Perm P) (r : P → P) (D : P → Bool) : Edge P → Edge P
  | .chain p => if D p then .first (s p) else .chain p
  | .first p => if D p then .chain p else .middle p
  | .middle p => if D p then .first p else .last p
  | .last p => if D p then .middle p else .last (r p)

-- An endpoint that an edge shares with the next one.
private def exitVertex (s : Perm P) (f : P → Z) (D : P → Bool) : Edge P → Vertex P Z
  | .chain p => if D p then .foot (s p) else .foot p
  | .first p => if D p then .foot p else .near p
  | .middle p => if D p then .near p else .far p
  | .last p => if D p then .far p else .center (f p)

private theorem exists_tour {D : P → Bool} (hD : ∀ p, D (s p) = !D p) {r : P → P}
    (hr : ∀ p, r (r p) = p) (hrD : ∀ p, D (r p) = !D p) (hrf : ∀ p, f (r p) = f p) {z : Z}
    (hz : ∃ p, f p = z) (link : ∀ p, f p ≠ z → ∃ q, f q = f p ∧ D q ∧ f (s q) = z) :
    ∃ σ : Perm (Edge P), (∀ x y, σ.SameCycle x y) ∧
      ∀ x, ∃ v, v ∈ ends s f x ∧ v ∈ ends s f (σ x) := by
  have := Fintype.ofFinite P
  have inj : Function.Injective (nextEdge s r D) := by
    intro x y h
    have hs := s.injective
    cases x <;> cases y <;> simp only [nextEdge] at h <;> split_ifs at h <;> grind
  have hx (x : Edge P) : exitVertex s f D x ∈ ends s f x := by
    cases x <;> simp only [exitVertex] <;> split_ifs <;> simp [ends]
  have hx' (x : Edge P) : exitVertex s f D x ∈ ends s f (nextEdge s r D x) := by
    cases x <;> simp only [exitVertex, nextEdge] <;> split_ifs <;> simp [ends, hrf]
  have conn (S : Setoid (Edge P)) (go : ∀ x, S x (nextEdge s r D x))
      (tie : ∀ x y, exitVertex s f D x = exitVertex s f D y → S x y) (x y : Edge P) : S x y := by
    -- Every edge is tied to the last edge of a path.
    have middle (p : P) : S (.middle p) (.last p) := by
      cases h : D p
      · simpa [nextEdge, h] using go (.middle p)
      · exact S.symm' (by simpa [nextEdge, h] using go (.last p))
    have first (p : P) : S (.first p) (.last p) := by
      refine S.trans' ?_ (middle p)
      cases h : D p
      · simpa [nextEdge, h] using go (.first p)
      · exact S.symm' (by simpa [nextEdge, h] using go (.middle p))
    have chain (p : P) (h : D p = true) : S (.chain p) (.last p) ∧ S (.chain p) (.last (s p)) :=
      ⟨S.trans' (S.symm' (by simpa [nextEdge, h] using go (.first p))) (first p),
        S.trans' (by simpa [nextEdge, h] using go (.chain p)) (first (s p))⟩
    have base (x : Edge P) : ∃ p, S x (.last p) := by
      cases x with
      | chain p =>
        cases h : D p
        · obtain ⟨q, rfl⟩ := s.surjective p
          have hq : D q = true := by simpa [hD] using h
          exact ⟨s q, S.trans' (tie (.chain (s q)) (.chain q) (by simp [exitVertex, h, hq]))
            (chain q hq).2⟩
        · exact ⟨p, (chain p h).1⟩
      | first p => exact ⟨p, first p⟩
      | middle p => exact ⟨p, middle p⟩
      | last p => exact ⟨p, S.refl' _⟩
    -- Paths to the same center are tied together.
    have same (p q : P) (h : f p = f q) : S (.last p) (.last q) := by
      have away (p : P) : ∃ p', D p' = false ∧ f p' = f p ∧ S (.last p) (.last p') := by
        cases h : D p
        · exact ⟨p, h, rfl, S.refl' _⟩
        · refine ⟨r p, by simp [hrD, h], hrf p, S.symm' ?_⟩
          simpa [nextEdge, hrD, h, hr] using go (.last (r p))
      obtain ⟨p', hp, hp', h₁⟩ := away p
      obtain ⟨q', hq, hq', h₂⟩ := away q
      refine S.trans' (S.trans' h₁ (tie _ _ ?_)) (S.symm' h₂)
      simp [exitVertex, hp, hq, hp', hq', h]
    obtain ⟨o, ho⟩ := hz
    have hub (x : Edge P) : S x (.last o) := by
      obtain ⟨p, hp⟩ := base x
      refine S.trans' hp ?_
      by_cases h : f p = z
      · exact same p o (h.trans ho.symm)
      · obtain ⟨q, hq, hDq, hs⟩ := link p h
        exact S.trans' (same p q hq.symm) (S.trans' (S.symm' (chain q hDq).1)
          (S.trans' (chain q hDq).2 (same _ _ (hs.trans ho.symm))))
    exact S.trans' (hub x) (S.symm' (hub y))
  obtain ⟨σ, hσ, h⟩ := exists_cyclic (exitVertex s f D)
    (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)) hx' conn
  exact ⟨σ, hσ, fun x => ⟨_, hx x, h x⟩⟩

end Root

/-! ### Line graphs of edge lists -/

-- Root vertices are named by triples of natural numbers.
private def meet (x y : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Bool :=
  decide (x.1 = y.1) || decide (x.1 = y.2) || (decide (x.2 = y.1) || decide (x.2 = y.2))

private def lineInstance (es : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) :
    HamiltonianCycleUndirectedInstance :=
  (es.length, ((List.range es.length) ×ˢ (List.range es.length)).filter fun p =>
    decide (p.1 < p.2) && meet (es.getD p.1 default) (es.getD p.2 default))

section LineInstance

variable {E V : Type} {es : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))}

private theorem mem_lineInstance {i j : ℕ} : (i, j) ∈ (lineInstance es).2 ↔
    (i < es.length ∧ j < es.length) ∧ i < j ∧ meet (es.getD i default) (es.getD j default) := by
  simp only [lineInstance, List.mem_filter, List.mem_product, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]

private theorem lineInstance_wellFormed (h : 0 < es.length) :
    HamiltonianCycleUndirected.WellFormed (lineInstance es) := by
  refine ⟨h, (List.nodup_range.product List.nodup_range).filter _, fun ⟨i, j⟩ hij => ?_⟩
  obtain ⟨⟨hi, hj⟩, hlt, -⟩ := mem_lineInstance.mp hij
  exact ⟨hi, hj, hlt.ne, fun h => hlt.not_gt (mem_lineInstance.mp h).2.1⟩

private theorem lineInstance_adj {i j : Fin es.length} :
    (Graph (lineInstance es)).Adj i j ↔ i ≠ j ∧ meet es[i] es[j] := by
  have symm : meet es[j] es[i] = meet es[i] es[j] := by
    rw [Bool.eq_iff_iff]
    simp only [meet, Bool.or_eq_true, decide_eq_true_eq]
    grind
  change (Karp.edgeGraph es.length (lineInstance es).2).Adj i j ↔ _
  rw [Karp.edgeGraph, fromRel_adj, mem_lineInstance, mem_lineInstance,
    List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt]
  change _ ∧ (_ ∧ _ ∧ meet es[i] es[j] = true ∨ _ ∧ _ ∧ meet es[j] es[i] = true) ↔ _
  rw [symm]
  have := i.isLt
  have := j.isLt
  rw [ne_eq, Fin.ext_iff]
  grind

private theorem exists_numbering {l : List E} (nd : l.Nodup) (all : ∀ x, x ∈ l)
    (name : E → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : ∃ e : E ≃ Fin (l.map name).length, ∀ x y,
      (Graph (lineInstance (l.map name))).Adj (e x) (e y) ↔ x ≠ y ∧ meet (name x) (name y) := by
  classical
  let e : E ≃ Fin (l.map name).length :=
    (nd.getEquivOfForallMemList l all).symm.trans (finCongr (List.length_map _).symm)
  have he (x : E) : (l.map name)[e x] = name x := by
    obtain ⟨i, rfl⟩ := (nd.getEquivOfForallMemList l all).surjective x
    simp [e]
  refine ⟨e, fun x y => ?_⟩
  rw [lineInstance_adj, he, he, e.injective.ne_iff]

private theorem isLineGraph_of_ends [Finite V] {N : ℕ} {G : SimpleGraph (Fin N)} (e : E ≃ Fin N)
    {ends : E → Sym2 V} (inj : Function.Injective ends) (loop : ∀ x, ¬ (ends x).IsDiag)
    (adj : ∀ x y, G.Adj (e x) (e y) ↔ x ≠ y ∧ ∃ v, v ∈ ends x ∧ v ∈ ends y) :
    MetaMathlibExt.SimpleGraph.IsLineGraph G := by
  let H : SimpleGraph V := fromEdgeSet (Set.range ends)
  let g : E ≃ H.edgeSet := Equiv.ofBijective
    (fun x => ⟨ends x, by rw [edgeSet_fromEdgeSet]; exact ⟨⟨x, rfl⟩, loop x⟩⟩)
    ⟨fun x y h => inj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      rw [edgeSet_fromEdgeSet] at hy
      obtain ⟨x, rfl⟩ := hy.1
      exact ⟨x, rfl⟩⟩
  let i : G ≃g H.lineGraph := ⟨e.symm.trans g, fun {a b} => by
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    simp only [Equiv.trans_apply, symm_apply_apply, lineGraph_adj_iff_exists, adj, ne_eq,
      g.apply_eq_iff_eq]
    rfl⟩
  exact ⟨_, _, ⟨i.trans (Iso.map (Finite.equivFin V) H).lineGraph⟩⟩

end LineInstance

/-! ### The root graph of a table of clauses -/

open ArrayPartition (entry)

-- Each row but the last describes a clause: entry `v` is 1 if the variable `v` occurs in it, 2 if
-- its negation does, and 0 otherwise. The last row is ignored.
private def vars (T : List (List ℕ)) : ℕ := T.flatten.length

-- The positions `j < 4` of a block that lead to its clause, for the entry `k`.
private def hits (k j : ℕ) : Bool :=
  decide (k = 1) && decide (j < 2) || decide (k = 2) && (decide (j = 1) || decide (j = 2))

-- The center to which position `t` of chain `i` leads. Chain `i < vars T` belongs to variable `i`
-- and has a block of four positions for each row; all positions outside `hits` lead to the last
-- center. Chain `vars T + c` belongs to center `c`, and all its positions lead there.
private def target (T : List (List ℕ)) (i t : ℕ) : ℕ :=
  if i < vars T then if hits (entry T (t / 4) i) (t % 4) then t / 4 else T.length - 1
  else i - vars T

private def nextCol (T : List (List ℕ)) (t : ℕ) : ℕ := if t + 1 < 4 * T.length then t + 1 else 0

-- The four edges at a position, with the feet named `(0, i, t)` and the centers `(3, c, 0)`.
private def block (T : List (List ℕ)) (i t : ℕ) : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
  [((0, i, t), (0, i, nextCol T t)), ((0, i, t), (1, i, t)), ((1, i, t), (2, i, t)),
    ((2, i, t), (3, target T i t, 0))]

private def rootEdges (T : List (List ℕ)) : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
  (List.range (vars T + T.length)).flatMap fun i => (List.range (4 * T.length)).flatMap (block T i)

variable {T : List (List ℕ)}

private abbrev Pos (T : List (List ℕ)) := Fin (vars T + T.length) × Fin (4 * T.length)

private def nextPos (T : List (List ℕ)) : Perm (Pos T) := (Equiv.refl _).prodCongr (finRotate _)

private theorem nextCol_eq {t : ℕ} (ht : t < 4 * T.length) :
    t + 1 < 4 * T.length ∧ nextCol T t = t + 1 ∨ t + 1 = 4 * T.length ∧ nextCol T t = 0 := by
  unfold nextCol
  split_ifs <;> omega

private theorem nextPos_val (p : Pos T) : ((nextPos T p).2 : ℕ) = nextCol T p.2 := by
  have := p.2.isLt
  have : NeZero (4 * T.length) := ⟨by omega⟩
  change (finRotate _ p.2).val = _
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, nextCol]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show p.2.val + 1 = 4 * T.length by omega, Nat.mod_self]

private theorem nextPos_ne (p : Pos T) : nextPos T p ≠ p ∧ nextPos T (nextPos T p) ≠ p := by
  have h₁ := nextPos_val p
  have h₂ := nextPos_val (nextPos T p)
  have := nextCol_eq p.2.isLt
  have := nextCol_eq (nextPos T p).2.isLt
  exact ⟨fun h => by rw [h] at h₁; omega, fun h => by rw [h] at h₂; omega⟩

private def center (p : Pos T) : Fin T.length :=
  ⟨target T p.1 p.2, by
    have := p.1.isLt
    have := p.2.isLt
    unfold target
    split_ifs <;> omega⟩

private theorem center_nextPos (p : Pos T) :
    (center (nextPos T p)).val = target T p.1 (nextCol T p.2) :=
  congrArg (target T p.1) (nextPos_val p)

private def edges (T : List (List ℕ)) : List (Edge (Pos T)) :=
  (List.finRange _).flatMap fun i => (List.finRange _).flatMap fun t =>
    [.chain (i, t), .first (i, t), .middle (i, t), .last (i, t)]

private theorem mem_edges (x : Edge (Pos T)) : x ∈ edges T := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and]
  cases x with
  | chain p | first p | middle p | last p => exact ⟨p.1, p.2, by simp⟩

private theorem edges_nodup (T : List (List ℕ)) : (edges T).Nodup := by
  rw [edges, List.nodup_flatMap]
  refine ⟨fun i _ => List.nodup_flatMap.mpr ⟨fun t _ => by simp, ?_⟩, ?_⟩
  · refine (List.nodup_finRange _).imp fun h => ?_
    simp [List.disjoint_left, h]
  · refine (List.nodup_finRange _).imp fun {i j} h => List.disjoint_left.mpr fun x hx hy => h ?_
    obtain ⟨t, -, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨u, -, hy⟩ := List.mem_flatMap.mp hy
    grind

private def vertexName : Vertex (Pos T) (Fin T.length) → ℕ × ℕ × ℕ
  | .foot p => (0, p.1, p.2)
  | .near p => (1, p.1, p.2)
  | .far p => (2, p.1, p.2)
  | .center z => (3, z, 0)

private def edgeName : Edge (Pos T) → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
  | .chain p => ((0, p.1, p.2), (0, p.1, nextCol T p.2))
  | .first p => ((0, p.1, p.2), (1, p.1, p.2))
  | .middle p => ((1, p.1, p.2), (2, p.1, p.2))
  | .last p => ((2, p.1, p.2), (3, target T p.1 p.2, 0))

private theorem rootEdges_eq (T : List (List ℕ)) : rootEdges T = (edges T).map edgeName := by
  simp only [rootEdges, edges, ← List.map_coe_finRange_eq_range, List.flatMap_map,
    List.map_flatMap]
  rfl

private theorem vertexName_injective : Function.Injective (vertexName (T := T)) := by
  rintro (p | p | p | z) (q | q | q | y) h <;>
    simp_all [vertexName, Prod.ext_iff, Fin.ext_iff]

private theorem meet_iff (x y : Edge (Pos T)) : meet (edgeName x) (edgeName y) ↔
    ∃ v, v ∈ ends (nextPos T) center x ∧ v ∈ ends (nextPos T) center y := by
  have key (x : Edge (Pos T)) :
      ∃ a b, ends (nextPos T) center x = s(a, b) ∧ edgeName x = (vertexName a, vertexName b) := by
    cases x with
    | chain p => exact ⟨_, _, rfl, by simp only [edgeName, vertexName, nextPos_val]; rfl⟩
    | first p | middle p | last p => exact ⟨_, _, rfl, rfl⟩
  obtain ⟨a, b, h, h'⟩ := key x
  obtain ⟨c, d, k, k'⟩ := key y
  rw [h, h', k, k']
  simp only [meet, Bool.or_eq_true, decide_eq_true_eq, vertexName_injective.eq_iff, Sym2.mem_iff,
    or_and_right, exists_or, exists_eq_left, or_assoc]

/-! ### Assignments and choices of chain edges -/

private def Satisfies (T : List (List ℕ)) (a : ℕ → Bool) : Prop :=
  ∀ c, c + 1 < T.length → ∃ v < vars T, entry T c v = if a v then 1 else 2

private theorem hits_iff {k j : ℕ} : hits k j ↔ k = 1 ∧ j < 2 ∨ k = 2 ∧ (j = 1 ∨ j = 2) := by
  simp [hits]

private theorem target_eq_iff {i t c : ℕ} (hi : i < vars T) (hc : c + 1 < T.length) :
    target T i t = c ↔ t / 4 = c ∧ hits (entry T c i) (t % 4) := by
  rw [target, ite_eq_left hi]
  split_ifs with h
  · exact ⟨fun e => ⟨e, e ▸ h⟩, And.left⟩
  · exact ⟨fun e => by omega, fun ⟨e, h'⟩ => absurd (e ▸ h') h⟩

private theorem satisfies_of_choice (hT : 0 < T.length) {D : Pos T → Bool}
    (hD : ∀ p, D (nextPos T p) = !D p)
    (cut : ∀ z, (∃ p, center p = z) → (∃ p : Pos T, center p ≠ z) →
      ∃ p, D p ∧ ¬ (center p = z ↔ center (nextPos T p) = z)) : ∃ a, Satisfies T a := by
  refine ⟨fun v => if h : v < vars T then !D (⟨v, by omega⟩, ⟨0, by omega⟩) else true,
    fun c hc => ?_⟩
  have alt (i : Fin (vars T + T.length)) (t : ℕ) (ht : t < 4 * T.length) :
      D (i, ⟨t, ht⟩) = (D (i, ⟨0, by omega⟩) ^^ decide (t % 2 = 1)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have e : nextPos T (i, ⟨t, by omega⟩) = (i, ⟨t + 1, ht⟩) :=
        Prod.ext rfl (Fin.ext ((nextPos_val _).trans (ite_eq_left ht)))
      rw [← e, hD, ih]
      rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h, Nat.add_mod]
  have all (z : ℕ) (hz : z < T.length) :
      center (T := T) (⟨vars T + z, by omega⟩, ⟨0, by omega⟩) = ⟨z, hz⟩ :=
    Fin.ext (by simp [center, target])
  obtain ⟨⟨i, t⟩, hp, hn⟩ := cut ⟨c, by omega⟩ ⟨_, all c (by omega)⟩
    ⟨_, by rw [all (T.length - 1) (by omega), ne_eq, Fin.ext_iff]; simp only; omega⟩
  rw [Fin.ext_iff, Fin.ext_iff, center_nextPos] at hn
  change ¬ (target T i t = c ↔ target T i (nextCol T t) = c) at hn
  by_cases hi : i.val < vars T
  · refine ⟨i, hi, ?_⟩
    rw [target_eq_iff hi hc, target_eq_iff hi hc, hits_iff, hits_iff] at hn
    rw [alt i t t.isLt] at hp
    have hs := nextCol_eq t.isLt
    simp only [hi, dite_true]
    cases h : D (i, ⟨0, by omega⟩) <;> simp [h] at hp ⊢ <;> omega
  · simp [target, hi] at hn

-- Pair the four positions of a block so that the two that lead to its clause are partners.
private def partner (T : List (List ℕ)) (i t : ℕ) : ℕ :=
  if entry T (t / 4) i = 2 then 4 * (t / 4) + (3 - t % 4) else if t % 2 = 0 then t + 1 else t - 1

private theorem partner_div (i t : ℕ) : partner T i t / 4 = t / 4 := by
  unfold partner
  split_ifs <;> omega

private theorem partner_partner (i t : ℕ) : partner T i (partner T i t) = t := by
  rw [partner, partner_div]
  unfold partner
  split_ifs <;> omega

private theorem target_partner (i t : ℕ) : target T i (partner T i t) = target T i t := by
  have h : hits (entry T (t / 4) i) (partner T i t % 4) = hits (entry T (t / 4) i) (t % 4) := by
    rw [Bool.eq_iff_iff, hits_iff, hits_iff, partner]
    split_ifs <;> omega
  rw [target, target, partner_div, h]

private theorem tour_of_satisfies {a : ℕ → Bool} (hT : 0 < T.length) (ha : Satisfies T a) :
    ∃ σ : Perm (Edge (Pos T)), (∀ x y, σ.SameCycle x y) ∧
      ∀ x, ∃ v, v ∈ ends (nextPos T) center x ∧ v ∈ ends (nextPos T) center (σ x) := by
  have bound (p : Pos T) : partner T p.1 p.2 < 4 * T.length := by
    have := partner_div (T := T) p.1 p.2
    omega
  refine exists_tour (D := fun p => decide (p.2.val % 2 = 0) ^^ a p.1) (fun p => ?_)
    (r := fun p => (p.1, ⟨partner T p.1 p.2, bound p⟩)) (fun p => ?_) (fun p => ?_) (fun p => ?_)
    (z := ⟨T.length - 1, by omega⟩)
    ⟨(⟨vars T + (T.length - 1), by omega⟩, ⟨0, by omega⟩), Fin.ext (by simp [center, target])⟩
    fun p hp => ?_
  · have := nextCol_eq p.2.isLt
    have h : decide (nextCol T p.2 % 2 = 0) = !decide (p.2.val % 2 = 0) := by
      rw [← decide_not, decide_eq_decide]
      omega
    rw [nextPos_val, h, Bool.not_xor]
    rfl
  · exact Prod.ext rfl (Fin.ext (partner_partner _ _))
  · have h : decide (partner T p.1 p.2 % 2 = 0) = !decide (p.2.val % 2 = 0) := by
      rw [← decide_not, decide_eq_decide, partner]
      split_ifs <;> omega
    simp only [h, Bool.not_xor]
  · exact Fin.ext (target_partner _ _)
  · obtain ⟨c, hc⟩ : ∃ c, c = target T p.1 p.2 := ⟨_, rfl⟩
    have hlt : c + 1 < T.length := by
      have := (center p).isLt
      rw [ne_eq, Fin.ext_iff] at hp
      simp only [center] at this hp
      omega
    obtain ⟨v, hv, h⟩ := ha c hlt
    let j := if a v then 1 else 2
    refine ⟨(⟨v, by omega⟩, ⟨4 * c + j, by grind⟩), Fin.ext ?_, ?_, Fin.ext ?_⟩
    · change target T v (4 * c + j) = target T p.1 p.2
      rw [← hc, target_eq_iff hv hlt, hits_iff, h]
      grind
    · change (decide ((4 * c + j) % 2 = 0) ^^ a v) = true
      grind
    · refine (center_nextPos _).trans ?_
      change target T v (nextCol T (4 * c + j)) = T.length - 1
      rw [nextCol, ite_eq_left (by grind), target, ite_eq_left hv,
        show (4 * c + j + 1) / 4 = c by grind, h]
      grind [hits]

private theorem lineInstance_iff (hT : 0 < T.length) :
    (WellFormed (lineInstance (rootEdges T)) ∧
      HamiltonianCycleUndirectedFeasible (lineInstance (rootEdges T))) ↔ ∃ a, Satisfies T a := by
  rw [rootEdges_eq]
  obtain ⟨e, he⟩ := exists_numbering (edges_nodup T) mem_edges edgeName
  simp only [meet_iff] at he
  have p : Pos T := (⟨0, by omega⟩, ⟨0, by omega⟩)
  have card : 3 ≤ ((edges T).map edgeName).length := by
    rw [List.length_map]
    exact ((by simp : [Edge.chain p, .first p, .middle p].Nodup).subperm
      fun x _ => mem_edges x).length_le
  have wf : WellFormed (lineInstance ((edges T).map edgeName)) := by
    have := nextPos_ne (T := T)
    refine ⟨lineInstance_wellFormed (by omega), isLineGraph_of_ends e ?_ ?_ he⟩
    · intro x y h
      cases x <;> cases y <;> simp only [ends, Sym2.eq_iff] at h <;> grind
    · rintro (_ | _ | _ | _) <;> simp [ends, (this _).1.symm]
  rw [and_iff_right wf]
  refine (and_iff_right card).trans
    ((isHamiltonian_iff_exists_perm e (by rwa [Fintype.card_fin])).trans ⟨?_, ?_⟩)
  · rintro ⟨σ, hσ, h⟩
    obtain ⟨D, hD, cut⟩ := exists_choice (fun p => (nextPos_ne p).1) hσ
      fun x => ((he _ _).mp (h x)).2
    exact satisfies_of_choice hT hD cut
  · rintro ⟨a, ha⟩
    obtain ⟨σ, hσ, h⟩ := tour_of_satisfies hT ha
    refine ⟨σ, hσ, fun x => (he _ _).mpr ⟨fun hx => ?_, h x⟩⟩
    have fixed (y : Edge (Pos T)) : y = x := ((hσ x y).eq_of_left hx.symm).symm
    exact absurd ((fixed (.first p)).trans (fixed (.middle p)).symm) (by simp)

/-! ### Polynomial time -/

section Computation

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem rawGetD {l : α → List β} {i : α → ℕ} (d : β) (hl : PolyRaw l) (hi : PolyRaw i) :
    PolyRaw fun a => (l a).getD (i a) d := by
  obtain ⟨F, hF, he⟩ := ((hl.pair hi).comp PolyRaw.dropTakeOne).append (.const [d])
  refine ⟨fun x => firstFrame (F x), hF.comp polyFirstFrame, fun a => ?_⟩
  simp only [he]
  rw [List.getD_eq_getElem?_getD, ← List.head?_drop]
  cases (l a).drop (i a) <;> simp [PolyRaw.encode_cons]

private theorem rawName {f g : α → ℕ × ℕ × ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := by
  have p₁ := (hf.comp .fst).pair (hg.comp .fst)
  have p₂ := ((hf.comp .snd).comp .fst).pair ((hg.comp .snd).comp .fst)
  have p₃ := ((hf.comp .snd).comp .snd).pair ((hg.comp .snd).comp .snd)
  refine (PolyRaw.boolOp Bool.and (p₁.comp .natEq)
    (PolyRaw.boolOp Bool.and (p₂.comp .natEq) (p₃.comp .natEq))).congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp [Prod.ext_iff]

private theorem rawBlock : PolyRaw fun a : (List (List ℕ) × ℕ) × ℕ => block a.1.1 a.1.2 a.2 := by
  have T : PolyRaw fun a : (List (List ℕ) × ℕ) × ℕ => a.1.1 := PolyRaw.fst.comp .fst
  have i : PolyRaw fun a : (List (List ℕ) × ℕ) × ℕ => a.1.2 := PolyRaw.fst.comp .snd
  have t : PolyRaw fun a : (List (List ℕ) × ℕ) × ℕ => a.2 := .snd
  have k (n : ℕ) : PolyRaw fun _ : (List (List ℕ) × ℕ) × ℕ => n := .const n
  have m := T.comp .length
  have v : PolyRaw fun a : (List (List ℕ) × ℕ) × ℕ => vars a.1.1 := (T.comp .flatten).comp .length
  have t' := t.comp .succ
  have t'' : PolyRaw fun a : (List (List ℕ) × ℕ) × ℕ => nextCol a.1.1 a.2 :=
    (((t'.pair (((k 4).pair m).comp BinaryNatArith.natMul_raw)).comp .natLt).ite t' (k 0)).congr
      fun a => by simp [nextCol]
  have c := (t.pair (k 4)).comp BinaryNatArith.natDiv_raw
  have j := (t.pair (k 4)).comp BinaryNatArith.natMod_raw
  have e := rawGetD 0 (rawGetD [] T c) i
  have hit := PolyRaw.boolOp Bool.or
    (PolyRaw.boolOp Bool.and ((e.pair (k 1)).comp .natEq) ((j.pair (k 2)).comp .natLt))
    (PolyRaw.boolOp Bool.and ((e.pair (k 2)).comp .natEq)
      (PolyRaw.boolOp Bool.or ((j.pair (k 1)).comp .natEq) ((j.pair (k 2)).comp .natEq)))
  have goal : PolyRaw fun a : (List (List ℕ) × ℕ) × ℕ => target a.1.1 a.1.2 a.2 :=
    (((i.pair v).comp .natLt).ite (hit.ite c ((m.pair (k 1)).comp BinaryNatArith.natSub_raw))
      ((i.pair v).comp BinaryNatArith.natSub_raw)).congr fun a => by simp [target, hits, entry]
  have x (n : ℕ) := (k n).pair (i.pair t)
  exact ((x 0).pair ((k 0).pair (i.pair t''))).cons (((x 0).pair (x 1)).cons
    (((x 1).pair (x 2)).cons (((x 2).pair ((k 3).pair (goal.pair (k 0)))).singleton)))

private theorem rawRootEdges : PolyRaw rootEdges := by
  have rows : PolyRaw fun T : List (List ℕ) => List.range (vars T + T.length) :=
    (((PolyRaw.listMap (f := fun _ x => [x]) PolyRaw.flatten PolyRaw.snd.singleton).append
      .id).comp .rangeLength).congr fun T => by
        simp only [vars, List.length_append, List.length_map]
  have twice : PolyRaw fun T : List (List ℕ) => T ++ T := PolyRaw.id.append .id
  have cols : PolyRaw fun T : List (List ℕ) => List.range (4 * T.length) :=
    ((twice.append twice).comp .rangeLength).congr fun T => by
      congr 1
      simp only [List.length_append]
      omega
  exact rows.listFlatMap (PolyRaw.listFlatMap (f := fun a : List (List ℕ) × ℕ => block a.1 a.2)
    (PolyRaw.fst.comp cols) rawBlock)

private theorem rawLineInstance : PolyRaw lineInstance := by
  have n : PolyRaw fun es : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) => List.range es.length :=
    .rangeLength
  have pairs : PolyRaw fun es : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) =>
      (List.range es.length) ×ˢ (List.range es.length) :=
    n.listFlatMap (f := fun (es : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) i =>
      (List.range es.length).map (Prod.mk i))
      (PolyRaw.listMap (f := fun a j => (a.2, j)) (PolyRaw.fst.comp n)
        ((PolyRaw.fst.comp .snd).pair .snd))
  let test (es : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) (p : ℕ × ℕ) :=
    decide (p.1 < p.2) && meet (es.getD p.1 default) (es.getD p.2 default)
  have ht : PolyRaw fun a : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ) => test a.1 a.2 := by
    have es := PolyRaw.fst (α := List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) (β := ℕ × ℕ)
    have x := rawGetD default es (PolyRaw.snd.comp .fst)
    have y := rawGetD default es (PolyRaw.snd.comp .snd)
    exact PolyRaw.boolOp Bool.and (PolyRaw.snd.comp .natLt) (PolyRaw.boolOp Bool.or
      (PolyRaw.boolOp Bool.or (rawName (x.comp .fst) (y.comp .fst))
        (rawName (x.comp .fst) (y.comp .snd)))
      (PolyRaw.boolOp Bool.or (rawName (x.comp .snd) (y.comp .fst))
        (rawName (x.comp .snd) (y.comp .snd))))
  refine PolyRaw.length.pair ((pairs.listFlatMap (f := fun es p => if test es p then [p] else [])
    (ht.ite PolyRaw.snd.singleton .nil)).congr fun es => ?_)
  induction List.range es.length ×ˢ List.range es.length with
  | nil => rfl
  | cons p l ih => cases h : test es p <;> simp_all [test]

end Computation

/-! ### The table of a dense formula -/

private def mark : Option Bool → ℕ
  | none => 0
  | some b => if b then 1 else 2

private def table (φ : CNF) (tail : List ℕ) : List (List ℕ) := φ.map (List.map mark) ++ [tail]

private theorem entry_table {φ : CNF} {tail : List ℕ} {c v : ℕ} (hc : c < φ.length) (b : Bool) :
    entry (table φ tail) c v = (if b then 1 else 2) ↔ φ[c][v]? = some (some b) := by
  have h : (table φ tail).getD c [] = φ[c].map mark := by
    rw [table, List.getD_append _ _ _ _ (by simpa using hc),
      List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map]
  rw [entry, h, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases φ[c][v]? with _ | _ | b' <;> cases b <;> try cases b'
  all_goals simp [mark]

private theorem sat_iff_satisfies (φ : CNF) (tail : List ℕ) :
    (∃ a, cnfSat φ a) ↔ ∃ a, Satisfies (table φ tail) a := by
  have size {c : ℕ} : c + 1 < (table φ tail).length ↔ c < φ.length := by simp [table]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun v => a.getD v false, fun c hc => ?_⟩
    have hc := size.mp hc
    obtain ⟨v, b, hv, hb⟩ := ha _ (List.getElem_mem hc)
    refine ⟨v, ?_, (entry_table hc _).mpr (by simpa [List.getD_eq_getElem?_getD, hb] using hv)⟩
    have hmem : φ[c].map mark ∈ table φ tail :=
      List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hc))
    have := (List.sublist_flatten_of_mem hmem).length_le
    have := (List.getElem?_eq_some_iff.mp hv).1
    simp only [vars, List.length_map] at *
    omega
  · rintro ⟨a, ha⟩
    refine ⟨(List.range (vars (table φ tail))).map a, fun C hC => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hC
    obtain ⟨v, hv, h⟩ := ha c (size.mpr hc)
    exact ⟨v, a v, (entry_table hc _).mp h, by simp [List.getElem?_range hv]⟩

private def quote (x : List Bool) : List Bool := x.flatMap fun b => [true, b]

-- Read the formula bits in pairs and write the canonical encoding of the table. The slots after the
-- last complete clause go into the last row.
private def readPair : Option Bool → Bool → Option Bool × List Bool
  | none, b => (some b, [])
  | some true, b => (none, quote (delimit (encodeNat (mark (some !b)))))
  | some false, b => (none, if b then quote (delimit (encodeNat (mark none))) else [false])

private def tableBits : List Bool → List Bool := scan readPair (fun _ => [false]) none

private theorem tableBits_eq (w : List Bool) :
    ∃ tail, tableBits w = bitEncode (table (decodeCNF w) tail) := by
  suffices ∀ C : Clause, ∃ tail, quote (bitEncode (C.reverse.map mark)) ++ tableBits w =
      bitEncode (table (decodeAux w C) tail) from this []
  intro C
  have close (x : List Bool) : quote x ++ [false] = delimit x := by
    induction x with
    | nil => rfl
    | cons b x ih => exact congrArg (true :: b :: ·) ih
  have push (o : Option Bool) (C : Clause) : quote (bitEncode ((o :: C).reverse.map mark)) =
      quote (bitEncode (C.reverse.map mark)) ++ quote (delimit (encodeNat (mark o))) := by
    simp [quote, PolyRaw.encode_append, PolyRaw.encode_cons, PolyRaw.encode_nil]
  induction w, C using decodeAux.induct with
  | case1 r C ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t, ?_⟩
    change _ ++ ([false] ++ tableBits r) = _
    rw [← List.append_assoc, close, decodeAux]
    exact congrArg _ ht
  | case2 r C ih | case3 b r C ih =>
    obtain ⟨t, ht⟩ := ih
    rw [push, List.append_assoc] at ht
    exact ⟨t, ht⟩
  | case4 w C h₁ h₂ h₃ =>
    refine ⟨C.reverse.map mark, ?_⟩
    have hw : tableBits w = [false] := by
      match w with
      | [] | [b] => rfl
      | a :: b :: r => cases a <;> cases b <;> grind
    rw [hw, close, decodeAux.eq_4 w C h₁ h₂ h₃]
    simp [table, PolyRaw.encode_cons, PolyRaw.encode_nil]

/-- **SAT reduces to HAMILTONIAN CIRCUIT on line graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT37]; Bertossi (1981). -/
public theorem satDec_polyManyOneRed_lineGraphHamiltonianCircuit :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec lineGraphHamiltonianCircuitDec := by
  apply (CookLevin.Hardness.denseSatDec_npHard _ SatVerifier.Machine.satDec_mem_NP).trans
  obtain ⟨F, hF, he⟩ := rawRootEdges.comp rawLineInstance
  refine ⟨F ∘ tableBits, IsPolyTime.comp (polyScan _ _ _) hF, fun w => ?_⟩
  obtain ⟨tail, ht⟩ := tableBits_eq w
  rw [Function.comp_apply, ht, he, Bool.eq_iff_iff]
  simp only [denseSatDec, lineGraphHamiltonianCircuitDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact (sat_iff_satisfies _ tail).trans (lineInstance_iff (by simp [table])).symm

end MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianCircuit
