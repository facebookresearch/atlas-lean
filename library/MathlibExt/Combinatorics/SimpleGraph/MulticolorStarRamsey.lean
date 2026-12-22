/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators

/-!
# Multicolor Ramsey numbers of stars

At the critical order, avoiding every star requires every color class to be regular of its full
allowed degree. Handshaking rules this out for odd degree on an odd number of vertices. For
sharpness, group round-robin matchings on an even host, or group cyclic differences in opposite
pairs when all degree allowances are even.
-/

namespace SimpleGraph

open Finset Function

variable {K V : Type*}

/-- **Forcing a star of a prescribed color.** An order $n$ forces the star targets $(m_i)$ if
in every edge coloring of $K_n$ some color $i$ contains a not necessarily induced copy of the
star with $m_i$ leaves. The leaves are distinct; their mutual edges need not have color $i$.

Source: Z. Luo, *Star-critical Ramsey numbers and regular Ramsey numbers for stars*,
[§1, pp. 1–2](https://arxiv.org/pdf/2308.07194#page=1), for the ordinary Ramsey arrow notation. -/
@[expose] public def ForcesStars (n : ℕ) (m : K → ℕ) : Prop :=
  ∀ C : TopEdgeLabeling (Fin n) K, ∃ i, Nonempty ((starGraph (none : Option (Fin (m i)))).Copy
    (C.labelGraph i))

private lemma star_copy_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    Nonempty ((starGraph (none : Option (Fin m))).Copy G) ↔ ∃ v, m ≤ G.degree v := by
  classical
  constructor
  · rintro ⟨f⟩
    let e : Fin m ↪ G.neighborSet (f none) :=
      ⟨fun i => ⟨f (some i), f.toHom.map_rel (starGraph_center_adj (by simp))⟩,
       fun _ _ h => Option.some.inj (f.injective (congrArg Subtype.val h))⟩
    exact ⟨f none, by simpa only [Fintype.card_fin, card_neighborSet_eq_degree] using
      Fintype.card_le_of_embedding e⟩
  · rintro ⟨v, hv⟩
    obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α := Fin m) (β := G.neighborSet v)
      (by simpa only [Fintype.card_fin, card_neighborSet_eq_degree] using hv)
    let f : Option (Fin m) → V := fun t => t.elim v fun j => (e j).val
    refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
    · intro a b hab; rw [starGraph_adj] at hab
      cases a <;> cases b
      · exact (hab.1 rfl).elim
      · exact (e _).property
      · exact Adj.symm (e _).property
      · simp at hab
    · intro a b h
      cases a with
      | none => cases b with
        | none => rfl
        | some j => exact ((e j).property.ne h).elim
      | some j => cases b with
        | none => exact ((e j).property.ne h.symm).elim
        | some k => exact congrArg some (e.injective (Subtype.ext h))

private lemma degree_sum [Fintype K] [Fintype V] [DecidableEq K] [DecidableEq V]
    (C : TopEdgeLabeling V K) (v : V) : ∑ i, (C.labelGraph i).degree v = Fintype.card V - 1 := by
  classical
  let S := (univ : Finset V).erase v
  let color (w : S) : K := C.get v w (mem_erase.mp w.property).1.symm
  have piece (i : K) : Fintype.card {w : S // color w = i} = (C.labelGraph i).degree v := by
    let e : {w : S // color w = i} ≃ (C.labelGraph i).neighborSet v :=
      { toFun := fun w => ⟨w.val.val, (TopEdgeLabeling.labelGraph_adj ..).2 ⟨_, w.property⟩⟩
        invFun := fun w => ⟨⟨w.val, mem_erase.mpr
          ⟨(show (C.labelGraph i).Adj v _ from w.property).ne.symm, mem_univ _⟩⟩,
          (TopEdgeLabeling.labelGraph_adj ..).1 w.property |>.choose_spec⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa only [card_neighborSet_eq_degree] using Fintype.card_congr e
  simp_rw [← piece, Fintype.card_subtype]
  rw [← card_eq_sum_card_fiberwise (f := color) (by simp)]
  simp [S]

private lemma forces_upper [Fintype K] (b : K → ℕ) {n : ℕ} (hn : 0 < n)
    (bound : (∑ i, b i) < n - 1 ∨ ((∑ i, b i) = n - 1 ∧ Odd n ∧ ∃ i, Odd (b i))) :
    ForcesStars n (fun i => b i + 1) := by
  classical
  intro C; by_contra! bad
  have le (v : Fin n) (i : K) : (C.labelGraph i).degree v ≤ b i := by
    have h := mt (star_copy_iff (C.labelGraph i) (b i + 1)).mpr (not_nonempty_iff.mpr (bad i))
    exact Nat.le_of_lt_succ (not_le.mp fun h' => h ⟨v, h'⟩)
  have total (v : Fin n) : ∑ i, (C.labelGraph i).degree v = n - 1 := by simpa using degree_sum C v
  rcases bound with h | ⟨h, hnodd, i, hi⟩
  · let v : Fin n := ⟨0, hn⟩
    have := sum_le_sum (s := univ) fun j _ => le v j
    have := total v
    omega
  · have eq (v : Fin n) : (C.labelGraph i).degree v = b i :=
      (sum_eq_sum_iff_of_le (fun j _ => le v j)).mp ((total v).trans h.symm) i (mem_univ _)
    have even := (C.labelGraph i).even_card_odd_degree_vertices
    exact (Nat.not_even_iff_odd.mpr hnodd) (by simpa [eq, hi] using even)

-- A fine color carries both its eventual color and a slot within that color. At each vertex
-- one extra tag distinguishes edges with the same slot (one tag for matchings, two for cycles).
private lemma obstruction [Fintype V] {B : Type*} [Fintype B] (cap : K → ℕ)
    (C : TopEdgeLabeling V (Σ i, Fin (cap i))) (tag : V → V → B)
    (hinj : ∀ v x y (hx : v ≠ x) (hy : v ≠ y), C.get v x hx = C.get v y hy →
      tag v x = tag v y → x = y) {n : ℕ} (hn : n ≤ Fintype.card V) :
    ¬ForcesStars n (fun i => cap i * Fintype.card B + 1) := by
  classical
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α := Fin n) (β := V) (by simpa using hn)
  let D := TopEdgeLabeling.pullback (C.compRight Sigma.fst) e
  intro h; obtain ⟨i, hi⟩ := h D
  obtain ⟨v, hv⟩ := (star_copy_iff _ _).mp hi
  let N := (D.labelGraph i).neighborSet v
  have ne (w : N) : e v ≠ e w.val :=
    e.injective.ne (show (D.labelGraph i).Adj v _ from w.property).ne
  let slot (w : N) := C.get (e v) (e w.val) (ne w)
  have fst (w : N) : (slot w).1 = i :=
    (TopEdgeLabeling.labelGraph_adj ..).mp w.property |>.choose_spec
  let f (w : N) : Fin (cap i) × B := ((slot w).2.cast (congrArg cap (fst w)), tag (e v) (e w.val))
  have inj : Injective f := by
    intro x y hxy
    apply Subtype.ext; apply e.injective; apply hinj _ _ _ (ne x) (ne y) _ (congrArg Prod.snd hxy)
    change slot x = slot y
    have hx := fst x; have hy := fst y
    have he : (slot x).2.val = (slot y).2.val := congrArg (fun z : Fin (cap i) × B => z.1.val) hxy
    generalize slot x = a at hx he ⊢; generalize slot y = b at hy he ⊢
    obtain ⟨a, u⟩ := a; obtain ⟨b, w⟩ := b; dsimp at hx hy; subst a; subst b
    exact congrArg (Sigma.mk i) (Fin.ext he)
  have small := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_prod, Fintype.card_fin, N, card_neighborSet_eq_degree] at small
  exact (Nat.not_succ_le_self _) (hv.trans small)

private def roundColor {d : ℕ} : Option (ZMod d) → Option (ZMod d) → ZMod d
  | none, none => 0
  | none, some x | some x, none => x + x
  | some x, some y => x + y

private lemma round_inj {d : ℕ} (hd : Odd d) (v x y : Option (ZMod d)) (hx : v ≠ x) (hy : v ≠ y)
    (h : roundColor v x = roundColor v y) : x = y := by
  have unit : IsUnit (2 : ZMod d) := by
    simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using
      (ZMod.unitOfCoprime 2 hd.coprime_two_left).isUnit
  cases v with
  | none =>
    cases x with
    | none => contradiction
    | some x => cases y with
      | none => contradiction
      | some y =>
        apply congrArg some
        apply unit.mul_right_inj.mp
        simpa only [two_mul, roundColor] using h
  | some v =>
    cases x <;> cases y <;> simp_all [roundColor]

private lemma even_host [Fintype K] (b : K → ℕ) {n d : ℕ} (hd : Odd d) (hs : d ≤ ∑ i, b i)
    (hn : n ≤ d + 1) : ¬ForcesStars n (fun i => b i + 1) := by
  classical
  have : NeZero d := ⟨by intro he; simp [he] at hd⟩
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α := ZMod d) (β := Σ i, Fin (b i)) (by
    simpa [ZMod.card] using hs)
  let C : TopEdgeLabeling (Option (ZMod d)) (Σ i, Fin (b i)) :=
    EdgeLabeling.mk (fun x y _ => e (roundColor x y)) (by
      intro x y _; cases x <;> cases y <;> simp [roundColor, add_comm])
  have := obstruction b C (fun _ _ => ()) (fun v x y hx hy heq _ =>
    round_inj hd v x y hx hy (e.injective heq)) (n := n) (by simpa [ZMod.card] using hn)
  simpa using this

-- There are p unoriented nonzero differences on the cyclic group of order 2p+1.
private def distanceSlot {p : ℕ} (z : ZMod (2 * p + 1)) (hz : z ≠ 0) : Fin p :=
  ⟨min z.val (-z).val - 1, by
    have hu := ZMod.val_lt z
    have hv := (ZMod.val_eq_zero z).not.mpr hz
    rw [ZMod.neg_val, ite_eq_right hz]
    omega⟩

private lemma distanceSlot_neg {p : ℕ} (z : ZMod (2 * p + 1)) (hz : z ≠ 0) :
    distanceSlot (-z) (neg_ne_zero.mpr hz) = distanceSlot z hz := by
  apply Fin.ext; simp [distanceSlot, min_comm]

private lemma odd_host [Fintype K] (a : K → ℕ) {n : ℕ} (hn : n ≤ 2 * (∑ i, a i) + 1) :
    ¬ForcesStars n (fun i => 2 * a i + 1) := by
  classical
  let p := ∑ i, a i
  let Z := ZMod (2 * p + 1)
  let e : Fin p ≃ (Σ i, Fin (a i)) := Fintype.equivOfCardEq (by simp [p])
  let C : TopEdgeLabeling Z (Σ i, Fin (a i)) := EdgeLabeling.mk
    (fun v x hx => e (distanceSlot (x - v) (sub_ne_zero.mpr (Ne.symm hx)))) (by
      intro v x hx; apply congrArg e
      convert! distanceSlot_neg (x - v) (sub_ne_zero.mpr (Ne.symm hx)) using 1; simp)
  let tag (v x : Z) : Bool := decide ((x - v).val ≤ (v - x).val)
  have ident (v x y : Z) (hx : v ≠ x) (hy : v ≠ y) (he : C.get v x hx = C.get v y hy)
      (ht : tag v x = tag v y) : x = y := by
    have hs := congrArg Fin.val (e.injective he)
    change min (x - v).val (-(x - v)).val - 1 = min (y - v).val (-(y - v)).val - 1 at hs
    simp only [neg_sub] at hs
    have pos (s t : Z) (hst : s ≠ t) : 0 < (s-t).val :=
      Nat.pos_of_ne_zero ((ZMod.val_eq_zero _).not.mpr (sub_ne_zero.mpr hst))
    have h1 := pos x v hx.symm; have h2 := pos v x hx
    have h3 := pos y v hy.symm; have h4 := pos v y hy
    change decide _ = decide _ at ht
    by_cases h : (x - v).val ≤ (v - x).val
    · have h' : (y - v).val ≤ (v - y).val := of_decide_eq_true (ht ▸ decide_eq_true h)
      have hxy : x - v = y - v := ZMod.val_injective _ (by omega)
      exact sub_left_inj.mp hxy
    · have h' : ¬(y - v).val ≤ (v - y).val := of_decide_eq_false (ht ▸ decide_eq_false h)
      have hxy : v - x = v - y := ZMod.val_injective _ (by omega)
      exact sub_right_inj.mp hxy
  have := obstruction a C tag ident (n := n) (by simpa [Z, p, ZMod.card] using hn)
  simpa [Nat.mul_comm] using this

private lemma least_budget [Fintype K] (b : K → ℕ) :
    let D := ∑ i, b i
    let k := (univ.filter fun i => Odd (b i)).card
    IsLeast {n | ForcesStars n (fun i => b i + 1)} (D + if 0 < k ∧ Even k then 1 else 2) := by
  classical
  let D := ∑ i, b i
  let S := univ.filter fun i => Odd (b i)
  have parity : Even D ↔ Even S.card := even_sum_iff_even_card_odd b
  have nonzero : 0 < S.card ↔ ∃ i, Odd (b i) := by simp [S, card_pos, Finset.Nonempty]
  change IsLeast _ (D + if 0 < S.card ∧ Even S.card then 1 else 2)
  split_ifs with h
  · have he := parity.mpr h.2
    have hd : 0 < D := by
      obtain ⟨i, hi⟩ := nonzero.mp h.1
      have hle : b i ≤ D := single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i)
      obtain ⟨v, hv⟩ := hi; omega
    constructor
    · apply forces_upper b (by omega)
      exact Or.inr ⟨by omega, by obtain ⟨j, hj⟩ := he; exact ⟨j, by omega⟩, nonzero.mp h.1⟩
    · intro n hn; by_contra! hlt
      apply even_host b (d := D - 1) _ (by dsimp [D]; omega) (by omega) hn
      obtain ⟨j, hj⟩ := he; exact ⟨j - 1, by omega⟩
  · constructor
    · apply forces_upper b (by omega)
      exact Or.inl (by change D < D + 2 - 1; omega)
    · intro n hn; by_contra! hlt
      by_cases he : Even D
      · have empty : ¬ 0 < S.card := fun hp => h ⟨hp, parity.mp he⟩
        have all_even (i) : Even (b i) :=
          Nat.not_odd_iff_even.mp fun hi => empty (nonzero.mpr ⟨i, hi⟩)
        let a (i : K) := b i / 2
        have eq (i) : 2 * a i = b i := by obtain ⟨j, hj⟩ := all_even i; dsimp [a]; omega
        have sum : 2 * (∑ i, a i) = D := by simp [mul_sum, eq, D]
        have imp := odd_host a (n := n) (by omega)
        change ForcesStars n (fun i => b i + 1) at hn
        exact imp (by simpa only [eq] using hn)
      · exact even_host b (Nat.not_even_iff_odd.mp he) le_rfl (by omega) hn

/-- **Multicolor Ramsey numbers of stars.** For positive leaf counts $m_i$ in a palette of $t$
colors, put $D=\sum_i m_i-t$ and let $k$ count the even $m_i$. The least order forcing a
monochromatic $K_{1,m_i}$ in its prescribed color $i$ for some $i$ is $D+1$ if $k$ is positive
and even, and $D+2$ otherwise.

Sources:
- E. J. Cockayne and P. J. Lorimer, *On Ramsey graph numbers for stars and stripes*,
  [Theorem 1, p. 31](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/1209949F827D70D4CF762E37F423565A/S0008439500065826a.pdf/div-class-title-on-ramsey-graph-numbers-for-stars-and-stripes-div.pdf#page=1),
  credit Burr and Roberts and report an independent proof.
- Z. Luo, [Theorem 1.1, p. 2](https://arxiv.org/pdf/2308.07194#page=2), gives the even-count
  formulation for at least two colors and leaf counts larger than one. The formula here also
  permits leaf count one and smaller palettes. -/
public theorem burrRoberts_starRamsey [Fintype K] (m : K → ℕ) (hm : ∀ i, 0 < m i) :
    let k := (univ.filter fun i => Even (m i)).card
    IsLeast {n | ForcesStars n m}
      (((∑ i, m i) - Fintype.card K) + if 0 < k ∧ Even k then 1 else 2) := by
  classical
  let b (i : K) := m i - 1
  have eq (i) : b i + 1 = m i := by dsimp [b]; have := hm i; omega
  have sum : (∑ i, b i) + Fintype.card K = ∑ i, m i := by
    simpa only [sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul, mul_one] using
      sum_congr (s₁ := univ) rfl (fun i _ => eq i)
  have par (i) : Odd (b i) ↔ Even (m i) := by
    rw [Nat.odd_iff, Nat.even_iff]; have := eq i; omega
  simpa only [eq, par, show (∑ i, b i) = (∑ i, m i) - Fintype.card K by omega] using least_budget b

end SimpleGraph
