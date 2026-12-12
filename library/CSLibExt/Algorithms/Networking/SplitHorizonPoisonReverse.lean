/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Networking.SplitHorizonRound

/-!
# Split horizon and poison reverse in distance-vector routing

For synchronous rounds with no retained advertisements, `split_horizon_poison_reverse` proves
both post-failure examples for every sequence of minimizing next hops. On the path `A - B - C`
with costs `c(A, B) = c(B, A) = 1` and `c(B, C) = 2`, the old routes to `C` have costs `3` via
`B` and `2` via `C`, respectively. After `B - C` fails, `B` loses its route in round one and
both routers have infinite estimates from round two on. In the unit-cost triangle `A, B, C`
with the single additional link `A - Z`, the old routes to `Z` have costs `1` via `Z` at `A`
and `2` via `A` at `B` and `C`. After `A - Z` fails, exactly one of the three routers has a
finite estimate in every round `k ≥ 3`, of value `k + 1`.

## References

* Alex C. Snoeren, *Distance-vector Routing*, Lecture 13 of CSE 123: Computer Networks,
  UC San Diego, Fall 2010, slides 13 (path), 15 (split horizon and poison reverse), and
  17 (triangle with destination `D`, named `Z` here). The synchronous round counts follow
  from the round model in `SplitHorizonRound`. The path topology and its adjacency facts
  after deleting `B - C` are as in `DistanceVector.count_to_infinity`.
  <https://cseweb.ucsd.edu/classes/fa10/cse123/lectures/123-fa10-l13.pdf>
-/

public section

namespace Cslib.Algorithms.Networking.DistanceVector

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {c : V → V → ℕ} {y : V}
  {D E : V → ℕ∞} {hop next : V → Option V}

private abbrev candidate (c : V → V → ℕ) (D : V → ℕ∞) (hop : V → Option V) (x v : V) : ℕ∞ :=
  (c x v : ℕ∞) + if hop v = some x then ⊤ else D v

private theorem distance_eq {x : V} {d : ℕ∞} (h : IsSplitHorizonStep G c y D hop E next)
    (hx : x ≠ y) (hl : ∀ v, G.Adj x v → d ≤ candidate c D hop x v)
    (hu : d = ⊤ ∨ ∃ v, G.Adj x v ∧ candidate c D hop x v = d) : E x = d := by
  have hd := (h x).1
  rw [step, ite_eq_right hx] at hd
  rw [hd]
  refine le_antisymm ?_ (le_iInf₂ hl)
  rcases hu with rfl | ⟨v, hv, he⟩
  · exact le_top
  · exact (iInf₂_le v hv).trans he.le

private theorem distance_top {x : V} (h : IsSplitHorizonStep G c y D hop E next) (hx : x ≠ y)
    (hall : ∀ v, G.Adj x v → candidate c D hop x v = ⊤) : E x = ⊤ :=
  distance_eq h hx (fun v hv ↦ (hall v hv).ge) (Or.inl rfl)

/-- In a split-horizon step from `D, hop` to `E, next` toward `y`, if `x ≠ y` and every
neighbour `v` of `x` either routes through `x` (`hop v = some x`, so its advertisement to `x`
is poisoned) or advertises `D v = ⊤`, then `E x = ⊤`. -/
private theorem distance_top_of_poisoned {x : V} (h : IsSplitHorizonStep G c y D hop E next)
    (hx : x ≠ y) (hall : ∀ v, G.Adj x v → hop v = some x ∨ D v = ⊤) : E x = ⊤ :=
  distance_top h hx fun v hv ↦ by rcases hall v hv with h | h <;> simp [candidate, h]

private theorem finite_next_hop {x : V} (h : IsSplitHorizonStep G c y D hop E next)
    (hx : x ≠ y) (hf : E x ≠ ⊤) :
    ∃ v, next x = some v ∧ G.Adj x v ∧ E x = candidate c D hop x v := by
  have hh := (h x).2
  rw [ite_eq_right hx] at hh
  cases hn : next x with
  | none => exact (hf (by simpa [hn] using hh)).elim
  | some v =>
    have hm : G.Adj x v ∧ E x ≠ ⊤ ∧ E x = candidate c D hop x v := by simpa [hn] using hh
    exact ⟨v, rfl, hm.1, hm.2.2⟩

private theorem distance_hop_of_strict_min {x v : V} {d : ℕ∞}
    (h : IsSplitHorizonStep G c y D hop E next) (hx : x ≠ y) (hv : G.Adj x v) (hf : d ≠ ⊤)
    (he : candidate c D hop x v = d)
    (hall : ∀ w, G.Adj x w → w ≠ v → d < candidate c D hop x w) :
    E x = d ∧ next x = some v := by
  have hd := distance_eq h hx (d := d) (fun w hw ↦ by
    by_cases hEq : w = v
    · subst w; exact he.ge
    · exact (hall w hw hEq).le) (Or.inr ⟨v, hv, he⟩)
  obtain ⟨w, hw, hadj, hval⟩ := finite_next_hop h hx (hd ▸ hf)
  have : w = v := not_ne_iff.mp fun hn ↦ (hall w hadj hn).ne (hd.symm.trans hval)
  exact ⟨hd, this ▸ hw⟩

private theorem path_after_failure (c : Fin 3 → Fin 3 → ℕ) (hAB : c 0 1 = 1)
    (D : ℕ → Fin 3 → ℕ∞) (hop : ℕ → Fin 3 → Option (Fin 3))
    (hB : D 0 1 = 2) (hAB₀ : hop 0 0 = some 1) (hBC₀ : hop 0 1 = some 2)
    (hstep : ∀ k, IsSplitHorizonStep ((pathGraph 3).deleteEdges {s(1, 2)}) c 2
      (D k) (hop k) (D (k + 1)) (hop (k + 1))) :
    D 1 1 = ⊤ ∧ ∀ k, 2 ≤ k → D k 0 = ⊤ ∧ D k 1 = ⊤ := by
  have hAadj (v : Fin 3) : ((pathGraph 3).deleteEdges {s(1, 2)}).Adj 0 v ↔ v = 1 := by
    fin_cases v <;> simp [pathGraph_adj]
  have hBadj (v : Fin 3) : ((pathGraph 3).deleteEdges {s(1, 2)}).Adj 1 v ↔ v = 0 := by
    fin_cases v <;> simp [pathGraph_adj]
  have h3 : (1 : ℕ∞) + 2 = 3 := by decide
  have hA₁ : D 1 0 = 3 ∧ hop 1 0 = some 1 :=
    distance_hop_of_strict_min (hstep 0) (by decide) ((hAadj 1).2 rfl) (by decide)
      (by simp [candidate, hAB, hB, hBC₀, h3])
      (fun v hv hne ↦ (hne ((hAadj v).1 hv)).elim)
  have hBtop (k : ℕ) (h : hop k 0 = some 1 ∨ D k 0 = ⊤) : D (k + 1) 1 = ⊤ :=
    distance_top_of_poisoned (hstep k) (by decide) fun v hv ↦ (hBadj v).1 hv ▸ h
  have hAtop (k : ℕ) (h : D k 1 = ⊤) : D (k + 1) 0 = ⊤ :=
    distance_top_of_poisoned (hstep k) (by decide) fun v hv ↦ (hAadj v).1 hv ▸ Or.inr h
  have hB₁ : D 1 1 = ⊤ := hBtop 0 (Or.inl hAB₀)
  refine ⟨hB₁, fun k hk ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction n with
  | zero => exact ⟨hAtop 1 hB₁, hBtop 1 (Or.inl hA₁.2)⟩
  | succ n ih => exact ⟨hAtop (2 + n) ih.2, hBtop (2 + n) (Or.inr ih.1)⟩

section Triangle

variable {T : SimpleGraph (Fin 4)} {cost : Fin 4 → Fin 4 → ℕ}

private theorem triangle_first {D E : Fin 4 → ℕ∞} {hop next : Fin 4 → Option (Fin 4)}
    (adj : ∀ x v, T.Adj x v ↔ x ≠ 3 ∧ v ≠ 3 ∧ x ≠ v)
    (unit : ∀ x v, T.Adj x v → cost x v = 1)
    (h : IsSplitHorizonStep T cost 3 D hop E next)
    (hA : D 0 = 1) (hB : D 1 = 2) (hC : D 2 = 2) (hAZ : hop 0 = some 3)
    (hBA : hop 1 = some 0) (hCA : hop 2 = some 0) :
    E 0 = ⊤ ∧ E 1 = 2 ∧ E 2 = 2 ∧ next 1 = some 0 ∧ next 2 = some 0 := by
  -- B and C still receive A's old advertisement in the first synchronous round.
  have hA' : E 0 = ⊤ := distance_top_of_poisoned h (by decide) fun v hv ↦ by
    fin_cases v <;> simp_all
  have h10 : T.Adj 1 0 := (adj 1 0).2 (by decide)
  have h20 : T.Adj 2 0 := (adj 2 0).2 (by decide)
  have h2 : (1 : ℕ∞) + 1 = 2 := by decide
  have hlt : (2 : ℕ∞) < 1 + 2 := by decide
  obtain ⟨hB', hnB⟩ := distance_hop_of_strict_min h (by decide) h10 (d := 2) (by decide)
    (by simp [candidate, unit 1 0 h10, hAZ, hA, h2]) (fun w hw hne ↦ by
      have hw' := (adj 1 w).1 hw
      have hc := unit 1 w hw
      fin_cases w <;> simp_all [candidate])
  obtain ⟨hC', hnC⟩ := distance_hop_of_strict_min h (by decide) h20 (d := 2) (by decide)
    (by simp [candidate, unit 2 0 h20, hAZ, hA, h2]) (fun w hw hne ↦ by
      have hw' := (adj 2 w).1 hw
      have hc := unit 2 w hw
      fin_cases w <;> simp_all [candidate])
  exact ⟨hA', hB', hC', hnB, hnC⟩

private theorem triangle_second {D E : Fin 4 → ℕ∞} {hop next : Fin 4 → Option (Fin 4)}
    (adj : ∀ x v, T.Adj x v ↔ x ≠ 3 ∧ v ≠ 3 ∧ x ≠ v)
    (unit : ∀ x v, T.Adj x v → cost x v = 1)
    (h : IsSplitHorizonStep T cost 3 D hop E next)
    (hA : D 0 = ⊤) (hB : D 1 = 2) (hC : D 2 = 2)
    (hBA : hop 1 = some 0) (hCA : hop 2 = some 0) :
    E 0 = ⊤ ∧ E 1 = 3 ∧ E 2 = 3 ∧ next 1 = some 2 ∧ next 2 = some 1 := by
  have hA' : E 0 = ⊤ := distance_top_of_poisoned h (by decide) fun v hv ↦ by
    fin_cases v <;> simp_all
  have h12 : T.Adj 1 2 := (adj 1 2).2 (by decide)
  have h21 : T.Adj 2 1 := (adj 2 1).2 (by decide)
  have h3 : (1 : ℕ∞) + 2 = 3 := by decide
  have hf : (3 : ℕ∞) < ⊤ := by decide
  obtain ⟨hB', hnB⟩ := distance_hop_of_strict_min h (by decide) h12 hf.ne
    (by simp [candidate, unit 1 2 h12, hCA, hC, h3]) (fun w hw hne ↦ by
      have hw' := (adj 1 w).1 hw
      fin_cases w <;> simp_all [candidate])
  obtain ⟨hC', hnC⟩ := distance_hop_of_strict_min h (by decide) h21 hf.ne
    (by simp [candidate, unit 2 1 h21, hBA, hB, h3]) (fun w hw hne ↦ by
      have hw' := (adj 2 w).1 hw
      fin_cases w <;> simp_all [candidate])
  exact ⟨hA', hB', hC', hnB, hnC⟩

private theorem triangle_third {D E : Fin 4 → ℕ∞} {hop next : Fin 4 → Option (Fin 4)}
    (adj : ∀ x v, T.Adj x v ↔ x ≠ 3 ∧ v ≠ 3 ∧ x ≠ v)
    (unit : ∀ x v, T.Adj x v → cost x v = 1)
    (h : IsSplitHorizonStep T cost 3 D hop E next)
    (hA : D 0 = ⊤) (hB : D 1 = 3) (hC : D 2 = 3)
    (hBC : hop 1 = some 2) (hCB : hop 2 = some 1) :
    E 0 = 4 ∧ E 1 = ⊤ ∧ E 2 = ⊤ := by
  have h01 : T.Adj 0 1 := (adj 0 1).2 (by decide)
  have h4 : (1 : ℕ∞) + 3 = 4 := by decide
  refine ⟨distance_eq h (by decide) ?_ (Or.inr ⟨1, h01, ?_⟩),
    distance_top_of_poisoned h (by decide) ?_, distance_top_of_poisoned h (by decide) ?_⟩
  · intro v hv
    have hv' := (adj 0 v).1 hv
    have hc := unit 0 v hv
    fin_cases v <;> simp_all [candidate]
  · simp [candidate, unit 0 1 h01, hB, hBC, h4]
  · intro v hv
    fin_cases v <;> simp_all
  · intro v hv
    fin_cases v <;> simp_all

private theorem triangle_advance {D E : Fin 4 → ℕ∞} {hop next : Fin 4 → Option (Fin 4)}
    (adj : ∀ x v, T.Adj x v ↔ x ≠ 3 ∧ v ≠ 3 ∧ x ≠ v)
    (unit : ∀ x v, T.Adj x v → cost x v = 1)
    (h : IsSplitHorizonStep T cost 3 D hop E next)
    {v u : Fin 4} {d : ℕ} (hv : v ≠ 3) (hu : u ≠ 3) (hvu : v ≠ u)
    (hd : D v = (d : ℕ∞)) (hh : hop v = some u) (ht : ∀ w, w ≠ 3 → w ≠ v → D w = ⊤) :
    ∃ x, x ≠ 3 ∧ x ≠ v ∧ E x = ((d + 1 : ℕ) : ℕ∞) ∧ next x = some v ∧
      ∀ w, w ≠ 3 → w ≠ x → E w = ⊤ := by
  -- The sole advertiser with a finite value suppresses it to `u`, leaving the third router.
  have third : ∀ v u : Fin 4, v ≠ 3 → u ≠ 3 → v ≠ u →
      ∃ x, x ≠ 3 ∧ x ≠ v ∧ x ≠ u ∧ ∀ w, w ≠ 3 → w ≠ v → w ≠ u → w = x := by
    decide
  obtain ⟨x, hx, hxv, hxu, hthird⟩ := third v u hv hu hvu
  have hxadj : T.Adj x v := (adj x v).2 ⟨hx, hv, hxv⟩
  obtain ⟨hE, hnext⟩ := distance_hop_of_strict_min h hx hxadj (ENat.natCast_ne_top (d + 1))
    (by simp [candidate, hh, hxu.symm, hd, unit x v hxadj, Nat.cast_add, add_comm])
    (fun w hw hwv ↦ by simp [candidate, ht w ((adj x w).1 hw).2.1 hwv])
  refine ⟨x, hx, hxv, hE, hnext, fun z hz hzx ↦ distance_top_of_poisoned h hz fun w hw ↦ ?_⟩
  by_cases hwv : w = v
  · subst w
    have hzu : z = u := not_ne_iff.mp fun hzu ↦ hzx (hthird z hz ((adj z v).1 hw).2.2 hzu)
    exact Or.inl (hzu ▸ hh)
  · exact Or.inr (ht w ((adj z w).1 hw).2.1 hwv)

private theorem triangle_after_failure
    (adj : ∀ x v, T.Adj x v ↔ x ≠ 3 ∧ v ≠ 3 ∧ x ≠ v)
    (unit : ∀ x v, T.Adj x v → cost x v = 1)
    (D : ℕ → Fin 4 → ℕ∞) (hop : ℕ → Fin 4 → Option (Fin 4))
    (hA : D 0 0 = 1) (hB : D 0 1 = 2) (hC : D 0 2 = 2) (hAZ : hop 0 0 = some 3)
    (hBA : hop 0 1 = some 0) (hCA : hop 0 2 = some 0)
    (hstep : ∀ k, IsSplitHorizonStep T cost 3 (D k) (hop k) (D (k + 1)) (hop (k + 1))) :
    ∀ k, 3 ≤ k → (∃! x : Fin 4, x ≠ 3 ∧ D k x ≠ ⊤) ∧
      ∀ x, x ≠ 3 → D k x ≠ ⊤ → D k x = ((k + 1 : ℕ) : ℕ∞) := by
  obtain ⟨hA₁, hB₁, hC₁, hBA₁, hCA₁⟩ :=
    triangle_first adj unit (hstep 0) hA hB hC hAZ hBA hCA
  obtain ⟨hA₂, hB₂, hC₂, hBC₂, hCB₂⟩ := triangle_second adj unit (hstep 1) hA₁ hB₁ hC₁ hBA₁ hCA₁
  obtain ⟨hA₃, hB₃, hC₃⟩ := triangle_third adj unit (hstep 2) hA₂ hB₂ hC₂ hBC₂ hCB₂
  have hs (k : ℕ) : ∃ v u : Fin 4, v ≠ 3 ∧ u ≠ 3 ∧ v ≠ u ∧
      D (3 + k) v = ((3 + k + 1 : ℕ) : ℕ∞) ∧ hop (3 + k) v = some u ∧
      ∀ w, w ≠ 3 → w ≠ v → D (3 + k) w = ⊤ := by
    induction k with
    | zero =>
      have hf : D 3 0 ≠ ⊤ := by rw [hA₃]; decide
      obtain ⟨u, hhop, hadj, _⟩ := finite_next_hop (hstep 2) (by decide) hf
      obtain ⟨_, hu, h0u⟩ := (adj 0 u).1 hadj
      refine ⟨0, u, by decide, hu, h0u, hA₃, hhop, fun w hw hw0 ↦ ?_⟩
      fin_cases w <;> simp_all
    | succ k ih =>
      obtain ⟨v, u, hv, hu, hvu, hd, hh, ht⟩ := ih
      obtain ⟨x, hx, hxv, he, hn, hinf⟩ :=
        triangle_advance adj unit (hstep (3 + k)) hv hu hvu hd hh ht
      exact ⟨x, v, hx, hv, hxv, he, hn, hinf⟩
  intro k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨v, u, hv, hu, hvu, hd, hh, ht⟩ := hs n
  refine ⟨⟨v, ⟨hv, by rw [hd]; exact ENat.natCast_ne_top _⟩, ?_⟩, ?_⟩
  · intro x hx
    by_contra hne
    exact hx.2 (ht x hx.1 hne)
  · intro x hx hf
    by_cases hxv : x = v
    · exact hxv ▸ hd
    · exact (hf (ht x hx hxv)).elim

end Triangle

/-- **Split horizon and poison reverse in distance-vector routing.** Fix either rule with
synchronous rounds, with no reuse of old advertisements (`IsSplitHorizonStep`). Round zero
contains the estimates and next hops from before the failure. Then:

* Take the path $A - B - C$ with vertices $0,1,2$ and costs $c(A,B)=c(B,A)=1$ and $c(B,C)=2$.
  Initially $A$ estimates $3$ to $C$ via $B$, and $B$ estimates $2$ to $C$ via $C$. After $B - C$
  fails, $B$ has infinite estimate in round one, and both $A$ and $B$ have infinite estimate
  in every round $k \ge 2$.
* Take the unit-cost triangle $A,B,C$ with the additional link $A - Z$, with vertices $0,1,2,3$
  respectively. Initially $A$ estimates $1$ to $Z$ via $Z$ and $B,C$ both estimate $2$ via $A$.
  After $A - Z$ fails, in every round $k \ge 3$ exactly one of $A,B,C$ has a finite estimate
  to $Z$, and its value is $k+1$, whichever minimizing next hops are chosen.

The destination's initial entry does not affect either conclusion, since it is isolated after
failure. Source: Alex C. Snoeren, *Distance-vector Routing*, CSE 123, Fall 2010, slides 13, 15 and
17; the round counts use the synchronous model, and $Z$ is called $D$ on slide 17. -/
theorem split_horizon_poison_reverse :
    (∀ (c : Fin 3 → Fin 3 → ℕ), c 0 1 = 1 → c 1 0 = 1 → c 1 2 = 2 →
      ∀ (D : ℕ → Fin 3 → ℕ∞) (hop : ℕ → Fin 3 → Option (Fin 3)),
        D 0 0 = 3 → D 0 1 = 2 → hop 0 0 = some 1 → hop 0 1 = some 2 →
        (∀ k, IsSplitHorizonStep ((pathGraph 3).deleteEdges {s(1, 2)}) c 2
          (D k) (hop k) (D (k + 1)) (hop (k + 1))) →
        D 1 1 = ⊤ ∧ ∀ k, 2 ≤ k → D k 0 = ⊤ ∧ D k 1 = ⊤) ∧
    (let G : SimpleGraph (Fin 4) := fromEdgeSet {s(0, 1), s(1, 2), s(2, 0), s(0, 3)}
     ∀ (c : Fin 4 → Fin 4 → ℕ), (∀ x v, G.Adj x v → c x v = 1) →
       ∀ (D : ℕ → Fin 4 → ℕ∞) (hop : ℕ → Fin 4 → Option (Fin 4)),
         D 0 0 = 1 → D 0 1 = 2 → D 0 2 = 2 →
         hop 0 0 = some 3 → hop 0 1 = some 0 → hop 0 2 = some 0 →
         (∀ k, IsSplitHorizonStep (G.deleteEdges {s(0, 3)}) c 3
           (D k) (hop k) (D (k + 1)) (hop (k + 1))) →
         ∀ k, 3 ≤ k → (∃! x : Fin 4, x ≠ 3 ∧ D k x ≠ ⊤) ∧
           ∀ x, x ≠ 3 → D k x ≠ ⊤ → D k x = ((k + 1 : ℕ) : ℕ∞)) := by
  constructor
  · intro c hAB _ _ D hop _ hB hAB₀ hBC₀ hstep
    exact path_after_failure c hAB D hop hB hAB₀ hBC₀ hstep
  · dsimp only
    intro c hcost D hop hA hB hC hAZ hBA hCA hstep
    refine triangle_after_failure ?_ ?_ D hop hA hB hC hAZ hBA hCA hstep
    · intro x v
      fin_cases x <;> fin_cases v <;> simp [fromEdgeSet]
    · intro x v hv
      exact hcost x v (deleteEdges_adj.mp hv).1

end Cslib.Algorithms.Networking.DistanceVector
