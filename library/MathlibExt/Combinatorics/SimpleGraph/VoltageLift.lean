/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.AlgebraicGraphTheory.Homomorphisms
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

/-!
# Ordinary voltage graphs and their derived covers

The fiber group acts on the right along a walk. The component of a starting sheet `g`
therefore meets the root fiber in a *left* coset `gH`, not in `Hg`.
`componentEquiv` identifies the components. `cycle_count`, `circuit_isCycle` and
`cycle_edges` describe exactly the preimage of a specified simple cycle, including its edges.
-/
namespace SimpleGraph.VoltageLift
open Function
variable {V Γ : Type*} {G : SimpleGraph V} [Group Γ]

/-- **Ordinary voltage assignment.** Label each dart by a group element and the reverse
dart by its inverse. No commutativity, orientation choice or connectedness is assumed.

Source: C. Dalfó, M. A. Fiol, S. Pavlíková and J. Širáň, [*Spectra and eigenspaces of arbitrary lifts of graphs*, §§2.1–2.3, pp. 3–5](https://arxiv.org/pdf/1903.10776v2#page=3), specialized to ordinary group voltages. -/
@[expose] public def Assignment (G : SimpleGraph V) (Γ : Type*) [Group Γ] :=
  {f : G.Dart → Γ // ∀ d, f d.symm = (f d)⁻¹}

variable (A : Assignment G Γ)

/-- **Voltage in a specified direction.** The ordered endpoints of the adjacency proof
determine the dart, so there is no separate orientation to keep in sync with a walk.

Source: Dalfó et al., [§2.1, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3). -/
@[expose] public def label {u v : V} (e : G.Adj u v) := A.val ⟨(u, v), e⟩
private lemma label_symm {u v : V} (e : G.Adj u v) : label A e.symm = (label A e)⁻¹ :=
  A.prop ⟨(u, v), e⟩

/-- **Derived graph of an ordinary voltage assignment.** Traversing `u → v` from sheet
`g` ends on sheet `g · α(u,v)`. Reverse darts give the symmetric adjacency relation.

Source: Dalfó et al., [§§2.1–2.3, pp. 3–5](https://arxiv.org/pdf/1903.10776v2#page=3), using the right multiplication action. -/
@[expose] public def derived : SimpleGraph (V × Γ) where
  Adj a b := ∃ e : G.Adj a.1 b.1, b.2 = a.2 * label A e
  symm := ⟨by rintro a b ⟨e, h⟩; exact ⟨e.symm, by rw [label_symm A e, h]; simp⟩⟩
  loopless := ⟨fun a ⟨e, _⟩ => e.ne rfl⟩

/-- **Cover projection.** Forget the sheet coordinate and preserve the base adjacency.
The inverse on each neighborhood is determined by right multiplication by the dart label.

Source: Dalfó et al., [§2.2, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3). -/
@[expose] public def proj : derived A →g G := ⟨Prod.fst, fun h => h.choose⟩

/-- **Local covering bijection.** Every neighbor of the base vertex has exactly one
neighbor above it at a specified lift vertex.

Source: Dalfó et al., [§2.2, pp. 3–4](https://arxiv.org/pdf/1903.10776v2#page=3). -/
@[expose] public def neighbors (u : V) (s : Γ) :
    (derived A).neighborSet (u, s) ≃ G.neighborSet u where
  toFun y := ⟨y.val.1, (proj A).map_rel y.prop⟩
  invFun y := ⟨(y.val, s * label A y.prop), y.prop, rfl⟩
  left_inv y := by apply Subtype.ext; exact Prod.ext rfl y.prop.choose_spec.symm
  right_inv _ := rfl

/-- **Net voltage of a walk.** Multiply labels in traversal order, with the empty
product equal to the identity. This order matters for a nonabelian group.

Source: Dalfó et al., [§2.1, p. 3 and §6, p. 17](https://arxiv.org/pdf/1903.10776v2#page=3), voltage products along walks. -/
@[expose] public def net {u v : V} (p : G.Walk u v) := (p.darts.map A.val).prod

private lemma net_cons {u v w} (e : G.Adj u v) (p : G.Walk v w) :
    net A (p.cons e) = label A e * net A p := rfl

/-- **Concatenation multiplies net voltages.** The first walk's factor is on the left.

Source: Dalfó et al., [§2.1, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3), the traversal convention. -/
public theorem net_append {u v w} (p : G.Walk u v) (q : G.Walk v w) :
    net A (p.append q) = net A p * net A q := by simp [net, Walk.darts_append]

/-- **Reversing a walk inverts its voltage.** Reversing the factor order as well as
inverting each factor makes the formula valid for noncommutative groups.

Source: Dalfó et al., [§2.1, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3), inverse labels on opposite darts. -/
public theorem net_reverse {u v} (p : G.Walk u v) : net A p.reverse = (net A p)⁻¹ := by
  induction p with
  | nil => simp [net]
  | cons e p ih =>
    rw [Walk.reverse_cons, net_append, ih]
    change (net A p)⁻¹ * (label A e.symm * 1) = (label A e * net A p)⁻¹
    rw [mul_one, label_symm A e, mul_inv_rev]

/-- **Lift starting at a prescribed sheet.** The output is an actual walk of the
derived graph, with its terminal sheet recorded in its type.

Source: Dalfó et al., [§§2.1–2.2, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3); iteration of the derived-edge rule. -/
@[expose] public def lift {u v : V} (p : G.Walk u v) (s : Γ) :
    (derived A).Walk (u, s) (v, s * net A p) :=
  match p with
  | .nil => Walk.nil.copy rfl (Prod.ext rfl (mul_one s).symm)
  | .cons e q =>
    ((lift q (s * label A e)).cons
      (show (derived A).Adj (_, s) (_, s * label A e) from ⟨e, rfl⟩)).copy rfl
        (Prod.ext rfl (mul_assoc ..))

/-- **Projection recovers the original walk.** In particular length and traversal
orientation are preserved, not just the set of visited vertices.

Source: Dalfó et al., [§2.2, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3). -/
public theorem map_lift {u v} (p : G.Walk u v) (s : Γ) : (lift A p s).map (proj A) = p := by
  induction p generalizing s with
  | nil => simp [lift, Walk.map_copy, proj]
  | cons e q ih => simp only [lift, Walk.map_copy, Walk.map_cons, ih]; rfl

private def prefixNet {u v} (p : G.Walk u v) (k : ℕ) := ((p.darts.take k).map A.val).prod

private lemma track {x y : V × Γ} (q : (derived A).Walk x y) (i : ℕ) :
    (q.getVert i).2 = x.2 * prefixNet A (q.map (proj A)) i := by
  induction q generalizing i with
  | nil => simp [prefixNet]
  | @cons x z y e q ih => cases i with
    | zero => simp [prefixNet]
    | succ i =>
      rw [Walk.getVert_cons_succ, ih]; obtain ⟨base, eq⟩ := e
      change z.2 * _ = x.2 * (label A base * prefixNet A (q.map (proj A)) i)
      rw [eq, mul_assoc]

/-- **A fixed-start lift is unique.** Two lifted walks with the same endpoints and the
same projected walk agree at every step and hence agree as walks.

Source: Dalfó et al., [§2.2, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3), the local bijection; uniqueness for walks follows here. -/
public theorem map_injective (x y : V × Γ) :
    Injective (fun q : (derived A).Walk x y => q.map (proj A)) := by
  intro p q eq; change p.map (proj A) = q.map (proj A) at eq
  apply Walk.ext_getVert; intro i; apply Prod.ext
  · exact (Walk.getVert_map (proj A) p i).symm.trans (congrArg (fun w => w.getVert i) eq) |>.trans
      (Walk.getVert_map (proj A) q i)
  · rw [track, track, eq]

/-- **Endpoint of every lifted walk.** The terminal sheet is the initial sheet times
the voltage of the projected walk. Together with projection and injectivity this gives
unique lifting even when the terminal sheet is not prescribed.

Source: Dalfó et al., [§2.1, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3), the right-action description. -/
public theorem endpoint {x y : V × Γ} (q : (derived A).Walk x y) :
    y.2 = x.2 * net A (q.map (proj A)) := by
  have h := track A q q.length; rw [Walk.getVert_length] at h
  have l : (q.map (proj A)).darts.length = q.length := by simp
  simpa only [prefixNet, ← l, List.take_length, net] using h

/-- **Reachability via base walks.** A sheet-to-sheet connection exists precisely
when a base walk between the projected vertices has the required voltage.

Source: Dalfó et al., [§2.1, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3), local voltage and connectivity. -/
public theorem reachable_iff (u v : V) (s t : Γ) :
    (derived A).Reachable (u, s) (v, t) ↔ ∃ p : G.Walk u v, t = s * net A p := by
  constructor
  · rintro ⟨q⟩; exact ⟨q.map (proj A), endpoint A q⟩
  · rintro ⟨p, rfl⟩; exact (lift A p s).reachable

/-- **Local voltage subgroup.** At a base vertex take all voltages of closed walks.
They already form a subgroup: reversal gives inverses, concatenation gives products.
There is no assumption that the subgroup is normal.

Source: Dalfó et al., [§2.1, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3), the local group at a base vertex. -/
public def localGroup (r : V) : Subgroup Γ where
  carrier := {h | ∃ p : G.Walk r r, net A p = h}
  one_mem' := ⟨.nil, rfl⟩
  mul_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨_, net_append A p q⟩
  inv_mem' := by rintro _ ⟨p, rfl⟩; exact ⟨_, net_reverse A p⟩

/-- **Connectivity within a fiber.** Two vertices over the same base point are
connected if and only if their sheets belong to the same left coset of the local group.

Source: Dalfó et al., [§§2.1–2.3, pp. 3–5](https://arxiv.org/pdf/1903.10776v2#page=3), local group orbits for regular lifts; the coset convention here follows right multiplication. -/
public theorem root_reachable (r : V) (s t : Γ) :
    (derived A).Reachable (r, s) (r, t) ↔ s⁻¹ * t ∈ localGroup A r := by
  rw [reachable_iff]; constructor
  · rintro ⟨p, rfl⟩; exact ⟨p, by simp⟩
  · rintro ⟨p, eq⟩; exact ⟨p, by rw [eq]; simp⟩

private def rootComponent (r : V) : Γ ⧸ localGroup A r → (derived A).ConnectedComponent :=
  Quotient.lift (fun s => (derived A).connectedComponentMk (r, s)) fun _ _ h =>
    ConnectedComponent.sound ((root_reachable A ..).mpr (QuotientGroup.leftRel_apply.mp h))

/-- **Components are the cosets of the local voltage group.** Over a connected simple
base graph every component meets the chosen root fiber, and two sheets there define
the same component exactly when they represent the same left coset.

Source: Dalfó et al., [§2.1, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3), the local-group orbit criterion; the component bijection is derived here. -/
public noncomputable def componentEquiv (r : V) (conn : G.Preconnected) :
    Γ ⧸ localGroup A r ≃ (derived A).ConnectedComponent := by
  refine Equiv.ofBijective (rootComponent A r) ⟨?_, ?_⟩
  · intro a b; induction a using Quotient.inductionOn with | _ s =>
    induction b using Quotient.inductionOn with | _ t =>
      intro eq; apply Quotient.sound; apply QuotientGroup.leftRel_apply.mpr
      exact (root_reachable A r s t).mp (ConnectedComponent.exact eq)
  · intro c; induction c using ConnectedComponent.ind with | _ x =>
      obtain ⟨v, t⟩ := x; obtain ⟨p⟩ := conn v r
      exact ⟨QuotientGroup.mk (t * net A p), ConnectedComponent.sound (lift A p t).reachable.symm⟩

/-- **Component represented by a sheet.** The component equivalence sends the coset of
`s` to the component of `(r,s)`, without choosing base paths for the other fibers.

Source: Dalfó et al., [§2.1, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3); identification on the root fiber. -/
public theorem componentEquiv_mk (r : V) (conn : G.Preconnected) (s : Γ) :
    componentEquiv A r conn (QuotientGroup.mk s) = (derived A).connectedComponentMk (r, s) := by
  unfold componentEquiv; rfl

/-- **Component count by subgroup index.** For a connected base with root $r$, the
components are indexed by the left cosets of the local group at $r$. For a finite sheet
group their number is the group order divided by the local subgroup order.

Source: Dalfó et al., [§§2.1–2.3, pp. 3–5](https://arxiv.org/pdf/1903.10776v2#page=3), local-group orbits; the index formula follows from the component bijection. -/
public theorem component_count (r : V) (conn : G.Preconnected) :
    Nat.card (derived A).ConnectedComponent = (localGroup A r).index :=
  (Nat.card_congr (componentEquiv A r conn)).symm

/-- **Connected regular lift criterion.** With a connected base and a root, the whole
derived graph is connected precisely when the based closed-walk voltages fill the group.

Source: Dalfó et al., [§2.1, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3), transitivity of the local group on sheets. -/
public theorem connected_iff (r : V) (conn : G.Preconnected) :
    (derived A).Connected ↔ localGroup A r = ⊤ := by
  constructor
  · intro h; apply top_unique; intro g _; have := (root_reachable A r 1 g).mp (h _ _)
    simpa using this
  · intro full; let _ : Nonempty (V × Γ) := ⟨(r, 1)⟩; refine ⟨?_⟩; rintro ⟨u, s⟩ ⟨v, t⟩
    obtain ⟨p⟩ := conn u r; obtain ⟨q⟩ := conn v r
    apply (lift A p s).reachable.trans; apply Reachable.trans _ (lift A q t).reachable.symm
    apply (root_reachable A r _ _).mpr; rw [full]; trivial

/-- **Voltages of a rooted set of generators.** Given paths `pᵥ` from the root to each
vertex with trivial root-path voltage at the root, normalize each dart by those paths.
The resulting elements generate exactly the local subgroup. For paths in a rooted
spanning tree the tree darts contribute the identity; all remaining darts are finite
generators when the graph is finite.

Source: Dalfó et al., [§2.1, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3), closed-walk generators; the reduction using chosen paths is derived here. -/
public theorem generators (r : V) (p : ∀ v, G.Walk r v) (base : net A (p r) = 1) :
    localGroup A r = Subgroup.closure (Set.range (fun d : G.Dart =>
      net A (p d.fst) * A.val d * (net A (p d.snd))⁻¹)) := by
  let K := Subgroup.closure (Set.range (fun d : G.Dart => net A (p d.fst)
    * A.val d * (net A (p d.snd))⁻¹))
  apply le_antisymm
  · have path {u v} (w : G.Walk u v) : net A (p u) * net A w * (net A (p v))⁻¹ ∈ K := by
      induction w with
      | nil => simp [net]
      | @cons u b v e w ih =>
        have gen : net A (p u) * label A e * (net A (p b))⁻¹ ∈ K :=
          Subgroup.subset_closure ⟨⟨(u, b), e⟩, rfl⟩
        have both := K.mul_mem gen ih; rw [net_cons]; convert both using 1; group
    rintro h ⟨w, rfl⟩; simpa only [base, one_mul, inv_one, mul_one] using path w
  · apply (Subgroup.closure_le _).mpr; rintro _ ⟨d, rfl⟩
    refine ⟨((p d.fst).append d.adj.toWalk).append (p d.snd).reverse, ?_⟩
    rw [net_append, net_append, net_reverse]; simp [net, Adj.toWalk]

section Cycles
variable {r : V}

/-- **Repeated traversal of a based closed walk.** Zero laps gives the empty walk;
positive laps retain the specified direction of traversal of the base walk.

Source: Dalfó et al., [§2.1, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3), voltage products on closed walks; repeated-lap notation is used here. -/
@[expose] public def laps (p : G.Walk r r) : ℕ → G.Walk r r
  | 0 => .nil
  | k + 1 => p.append (laps p k)

private lemma laps_length (p : G.Walk r r) (k : ℕ) : (laps p k).length = k * p.length := by
  induction k with
  | zero => simp [laps]
  | succ k ih => simp [laps, ih, Nat.succ_mul, add_comm]
private lemma net_laps (p : G.Walk r r) (k : ℕ) : net A (laps p k) = net A p ^ k := by
  induction k with
  | zero => simp [laps, net]
  | succ k ih => rw [laps, net_append, ih, pow_succ']

/-- **Return times in one root fiber.** After `k` laps the lifted endpoint is back on
its starting sheet if and only if the order of the net voltage divides `k`.

Source: Dalfó et al., [§§2.1–2.3, pp. 3–5](https://arxiv.org/pdf/1903.10776v2#page=3); the divisibility statement is derived from the right action. -/
public theorem returns_iff (p : G.Walk r r) (s : Γ) (k : ℕ) :
    s * net A (laps p k) = s ↔ orderOf (net A p) ∣ k := by
  rw [net_laps, orderOf_dvd_iff_pow_eq_one]; simp

/-- **Closed lift at the order of the net voltage.** If the net voltage has finite order,
this many laps give the first positive return to the starting sheet. For a simple base
cycle in a finite sheet group the resulting walk is a simple cycle. If the net voltage
has infinite order, `orderOf` is zero: this definition gives the empty walk, not a
positive return.

Source: Gross and Tucker, *Topological Graph Theory* (not read; unverified); Dalfó et al., [§§2.1–2.3, pp. 3–5](https://arxiv.org/pdf/1903.10776v2#page=3), the lift convention; the first-return construction is derived here. -/
@[expose] public noncomputable def circuit (p : G.Walk r r) (s : Γ) :
    (derived A).Walk (r, s) (r, s) :=
  (lift A (laps p (orderOf (net A p))) s).copy rfl
    (Prod.ext rfl ((returns_iff A p s _).mpr dvd_rfl))

/-- **Length of the lifted circuit.** Count passages, rather than just distinct
vertices: each lap has the full base length, and there are `ord(h)` laps.

Source: Dalfó et al., [§2.1, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3); the length follows from projection and the order of the net voltage. -/
public theorem circuit_length (p : G.Walk r r) (s : Γ) :
    (circuit A p s).length = orderOf (net A p) * p.length := by
  rw [circuit, Walk.length_copy, ← Walk.length_map (proj A), map_lift]; exact laps_length p _

-- Address a point within a repeated walk by a lap number and an offset inside that
-- lap, excluding its repeated terminal vertex. Earlier full laps act on the left
-- of the within-lap product; the initial sheet is further to the left.
private lemma base_pos (p : G.Walk r r) {b k j : ℕ} (hb : b < k) (hj : j < p.length) :
    (laps p k).getVert (b * p.length + j) = p.getVert j ∧
      prefixNet A (laps p k) (b * p.length + j) = net A p ^ b * prefixNet A p j := by
  induction b generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => simp [laps, hj, Walk.getVert_append, prefixNet, Walk.darts_append,
                       List.take_append_of_le_length (show j ≤ p.darts.length by simpa using hj.le)]
  | succ b ih =>
    cases k with
    | zero => omega
    | succ k =>
      have smaller :=  ih (k := k) (by omega)
      have idx : (b + 1) * p.length + j = p.length + (b * p.length + j) := by
        rw [Nat.succ_mul]; omega
      rw [idx, laps, Walk.getVert_append, ite_eq_right (by omega), Nat.add_sub_cancel_left]
      refine ⟨smaller.1, ?_⟩
      simp only [prefixNet, Walk.darts_append, List.take_append, Walk.length_darts] at *
      rw [List.take_of_length_le (by simp), Nat.add_sub_cancel_left, List.map_append,
        List.prod_append]
      rw [smaller.2, pow_succ', mul_assoc]; rfl

private lemma lifted_pos (p : G.Walk r r) (s : Γ) {b j : ℕ} (hb : b < orderOf (net A p))
    (hj : j < p.length) :
    (circuit A p s).getVert (b * p.length + j) =
      (p.getVert j, (s * net A p ^ b) * prefixNet A p j) := by
  set q := lift A (laps p (orderOf (net A p))) s
  have mp : q.map (proj A) = laps p (orderOf (net A p)) := map_lift ..
  have pos := base_pos A p hb hj
  rw [circuit, Walk.getVert_copy]; change q.getVert _ = _; apply Prod.ext
  · have eq := congrArg (fun w : G.Walk r r => w.getVert (b * p.length + j)) mp
    exact (Walk.getVert_map (proj A) q _).symm.trans (eq.trans pos.1)
  · rw [track]; change s * prefixNet A ((q.map (proj A)) : G.Walk r r) _ = _
    have eq := congrArg (fun w : G.Walk r r => prefixNet A w (b * p.length + j)) mp
    exact (congrArg (s * ·) (eq.trans pos.2)).trans (mul_assoc ..).symm

private lemma split_pos (L i : ℕ) : (i / L) * L + i % L = i := by
  rw [Nat.mul_comm, add_comm, Nat.mod_add_div]

private lemma half_inj (p : G.Walk r r) (hp : p.IsCycle) (s : Γ) :
    Set.InjOn (circuit A p s).getVert {i | i < (circuit A p s).length} := by
  intro i hi j hj eq; rw [Set.mem_ofPred_eq, circuit_length] at hi hj
  let L := p.length; have pos : 0 < L := by have := hp.three_le_length; dsimp [L]; omega
  have bi : i / L < orderOf (net A p) := (Nat.div_lt_iff_lt_mul pos).mpr hi
  have bj : j / L < orderOf (net A p) := (Nat.div_lt_iff_lt_mul pos).mpr hj
  have m := Nat.mod_lt i pos; have m' := Nat.mod_lt j pos
  have a := lifted_pos A p s bi m; have b := lifted_pos A p s bj m'
  rw [show i / L * p.length + i % L = i from split_pos L i] at a
  rw [show j / L * p.length + j % L = j from split_pos L j] at b
  rw [a, b] at eq; obtain ⟨v, h⟩ := Prod.mk.inj eq
  have off : i % L = j % L := hp.getVert_injOn'
    (by change _ ≤ L - 1; omega) (by change _ ≤ L - 1; omega) v
  rw [off] at h; have pow := mul_left_cancel (mul_right_cancel h)
  have lap : i / L = j / L := by
    have e := pow_inj_mod.mp pow; simpa [Nat.mod_eq_of_lt bi, Nat.mod_eq_of_lt bj] using e
  calc i = (i / L) * L + i % L := (split_pos ..).symm
       _ = j := by rw [lap, off, split_pos]

/-- **Simplicity of a lifted simple cycle for a finite sheet group.** Two coincident
vertices before the first return must have the same offset on the simple base cycle.
Canceling the common prefix voltage then gives equal powers of the net voltage. Before
its order these powers distinguish the laps.

Source: Dalfó et al., [§§2.1–2.3, pp. 3–5](https://arxiv.org/pdf/1903.10776v2#page=3); the simple-cycle assertion is derived here. -/
public theorem circuit_isCycle [Finite Γ] (p : G.Walk r r) (hp : p.IsCycle) (s : Γ) :
    (circuit A p s).IsCycle := by
  let q := circuit A p s; have sz : 3 ≤ q.length := by
    rw [show q.length = _ from circuit_length A p s]
    exact hp.three_le_length.trans (Nat.le_mul_of_pos_left _ (orderOf_pos _))
  apply Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr; refine ⟨?_, sz⟩
  apply (Walk.IsPath.getVert_injOn_iff q.dropLast).mp; intro i hi j hj eq
  simp only [Set.mem_ofPred_eq, Walk.length_dropLast] at hi hj
  have a : i < q.length := by omega
  have b : j < q.length := by omega
  rw [Walk.getVert_dropLast a, Walk.getVert_dropLast b] at eq; exact half_inj A p hp s a b eq

/-- **Support of a circuit above a based walk.** Record the vertices visited by `circuit`.
For a finite sheet group and a simple base cycle this is the vertex set of one lifted
cycle. For infinite-order net voltage the circuit is empty and its support consists only
of its starting vertex.

Source: Dalfó et al., [§2.1, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3), lifted vertices and arcs; unrooting the first-return circuit is performed here. -/
@[expose] public def cycleSet (p : G.Walk r r) (s : Γ) : Set (V × Γ) :=
  {y | y ∈ (circuit A p s).support}

private lemma normal_form [Finite Γ] (p : G.Walk r r) (hp : p.IsCycle) (s : Γ) (y : V × Γ) :
    y ∈ cycleSet A p s ↔ ∃ j < p.length, ∃ z ∈ Subgroup.zpowers (net A p),
      (p.getVert j, (s * z) * prefixNet A p j) = y := by
  classical
  let L := p.length; let d := orderOf (net A p); let q := circuit A p s
  have pos : 0 < L := by have := hp.three_le_length; dsimp [L]; omega
  have len : q.length = d * L := circuit_length ..
  constructor
  · intro member; obtain ⟨i, eq, le⟩ := Walk.mem_support_iff_exists_getVert.mp
      (show y ∈ q.support from member)
    by_cases stop : i = q.length
    · subst i; rw [Walk.getVert_length] at eq; subst y
      exact ⟨0, pos, 1, Subgroup.one_mem _, by simp [prefixNet]⟩
    · have lt : i < d * L := by omega
      have hi := (Nat.div_lt_iff_lt_mul pos).mpr lt; have hj := Nat.mod_lt i pos
      have addr := lifted_pos A p s hi hj
      rw [show i / L * p.length + i % L = i from split_pos ..] at addr
      exact ⟨i % L, hj, net A p ^ (i / L), Subgroup.npow_mem_zpowers .., addr.symm.trans eq⟩
  · rintro ⟨j, hj, z, mem, rfl⟩
    obtain ⟨b, bm, rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp mem)
    have eq := lifted_pos A p s (Finset.mem_range.mp bm) hj
    exact eq ▸ Walk.getVert_mem_support (circuit A p s) (b * p.length + j)

private lemma overlap [Finite Γ] (p : G.Walk r r) (hp : p.IsCycle) {s t : Γ} {y : V × Γ}
    (ys : y ∈ cycleSet A p s) (yt : y ∈ cycleSet A p t) : s⁻¹ * t ∈ Subgroup.zpowers (net A p) := by
  obtain ⟨i, hi, z, zm, eq⟩ := (normal_form A p hp s y).mp ys
  obtain ⟨j, hj, w, wm, eq'⟩ := (normal_form A p hp t y).mp yt
  obtain ⟨off, h⟩ := Prod.mk.inj (eq.trans eq'.symm)
  have ij : i = j := hp.getVert_injOn' (by change i ≤ _; omega) (by change j ≤ _; omega) off
  subst j; have sw := mul_right_cancel h
  have e : s⁻¹ * t = z * w⁻¹ := by
    calc s⁻¹ * t = s⁻¹ * (t * w) * w⁻¹ := by group
         _ = z * w⁻¹ := by rw [← sw]; group
  exact e ▸ (Subgroup.zpowers _).mul_mem zm ((Subgroup.zpowers _).inv_mem wm)

private lemma set_subset [Finite Γ] (p : G.Walk r r) (hp : p.IsCycle) {s t : Γ}
    (h : s⁻¹ * t ∈ Subgroup.zpowers (net A p)) : cycleSet A p t ⊆ cycleSet A p s := by
  intro y m; obtain ⟨j, hj, z, zm, rfl⟩ := (normal_form A p hp t y).mp m
  exact (normal_form A p hp s _).mpr ⟨j, hj, (s⁻¹ * t) * z,
    (Subgroup.zpowers _).mul_mem h zm, by simp [mul_assoc]⟩

/-- **Coincidence of first-return cycles.** In a finite sheet group over a simple base
cycle, two circuits have equal supports exactly when their initial sheets lie in the same
left coset of the cyclic subgroup generated by the net voltage. Otherwise they are
vertex-disjoint, not just different as based walks.

Source: Dalfó et al., [§2.1, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3), right multiplication on the sheets; the partition for one cycle is derived here. -/
public theorem cycleSet_eq_iff [Finite Γ] (p : G.Walk r r) (hp : p.IsCycle) (s t : Γ) :
    cycleSet A p s = cycleSet A p t ↔ s⁻¹ * t ∈ Subgroup.zpowers (net A p) := by
  constructor
  · intro eq; have m : (r, t) ∈ cycleSet A p t := Walk.start_mem_support _
    exact overlap A p hp (eq.symm ▸ m) m
  · intro h; apply Set.Subset.antisymm _ (set_subset A p hp h)
    exact set_subset A p hp (by simpa using (Subgroup.zpowers _).inv_mem h)

/-- **Different cosets give disjoint lifted cycles.** For a simple base cycle and finite
sheet group, no lifted vertex lies in cycles indexed by different cosets. The assertion
concerns the actual supports in the derived graph.

Source: Dalfó et al., [§2.1, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3); disjointness follows here by canceling the within-lap voltage. -/
public theorem disjoint_cycleSets [Finite Γ] (p : G.Walk r r) (hp : p.IsCycle) {s t : Γ}
    (ne : s⁻¹ * t ∉ Subgroup.zpowers (net A p)) : Disjoint (cycleSet A p s) (cycleSet A p t) :=
  Set.disjoint_left.mpr (fun _ hs ht => ne (overlap A p hp hs ht))

/-- **The cycle sets exhaust the preimage of a simple base cycle.** For a finite sheet
group, a derived vertex belongs to a lifted cycle precisely when its first coordinate lies on the
original cycle. Edges elsewhere in the base do not affect this assertion.

Source: Dalfó et al., [§§2.1–2.2, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3); exhaustion for the regular lift is derived here. -/
public theorem covers_cycle [Finite Γ] (p : G.Walk r r) (hp : p.IsCycle) (y : V × Γ) :
    (∃ s, y ∈ cycleSet A p s) ↔ y.1 ∈ p.support := by
  constructor
  · rintro ⟨s, m⟩; obtain ⟨j, _, _, _, rfl⟩ := (normal_form A p hp s y).mp m
    exact Walk.getVert_mem_support ..
  · intro m; obtain ⟨i, e, le⟩ := Walk.mem_support_iff_exists_getVert.mp m
    have addr : ∃ j < p.length, p.getVert j = y.1 := by
      by_cases stop : i = p.length
      · subst i; exact ⟨0, by have := hp.three_le_length; omega, by simpa using e⟩
      · exact ⟨i, lt_of_le_of_ne le stop, e⟩
    obtain ⟨j, hj, je⟩ := addr
    refine ⟨y.2 * (prefixNet A p j)⁻¹,
      (normal_form A p hp _ _).mpr ⟨j, hj, 1, Subgroup.one_mem _, ?_⟩⟩
    exact Prod.ext je (by simp)

/-- **Enumeration of the cycles above a specified simple cycle.** For a finite sheet
group, cosets of the cyclic voltage subgroup biject with the distinct first-return cycle
supports. The count is for this base cycle, not for all cycles in the derived graph.

Source: Dalfó et al., [§§2.1–2.3, pp. 3–5](https://arxiv.org/pdf/1903.10776v2#page=3); the orbit bijection for a single cycle is derived here. -/
public noncomputable def cycleEquiv [Finite Γ] (p : G.Walk r r) (hp : p.IsCycle) :
    Γ ⧸ Subgroup.zpowers (net A p) ≃ Set.range (cycleSet A p) := by
  let f : Γ ⧸ Subgroup.zpowers (net A p) → Set.range (cycleSet A p) :=
    Quotient.lift (fun s => ⟨cycleSet A p s, s, rfl⟩) fun s t h => Subtype.ext
      ((cycleSet_eq_iff A p hp s t).mpr (QuotientGroup.leftRel_apply.mp h))
  apply Equiv.ofBijective f; constructor
  · intro x y; induction x using Quotient.inductionOn with | _ s =>
      induction y using Quotient.inductionOn with | _ t =>
        intro eq; apply Quotient.sound; apply QuotientGroup.leftRel_apply.mpr
        exact (cycleSet_eq_iff A p hp s t).mp (congrArg Subtype.val eq)
  · rintro ⟨_, s, rfl⟩; exact ⟨QuotientGroup.mk s, rfl⟩

/-- **Number of lifted cycles.** For a finite group, a simple cycle of net voltage `h`
gives `|Γ|/ord(h)` pairwise disjoint simple cycles, each of length `ord(h)` times the
base length. This count is valid for a nonabelian group as well.

Source: Gross and Tucker, *Topological Graph Theory* (not read; unverified); Dalfó et al., [§2.1, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3); counting the cyclic orbits is derived here. -/
public theorem cycle_count [Finite Γ] (p : G.Walk r r) (hp : p.IsCycle) :
    Nat.card (Set.range (cycleSet A p)) = Nat.card Γ / orderOf (net A p) := by
  classical
  rw [← Nat.card_congr (cycleEquiv A p hp), ← Subgroup.index_eq_card, Subgroup.index_eq_card_div]
  congr 1; let _ := Fintype.ofFinite Γ; rw [Nat.card_eq_fintype_card, Fintype.card_zpowers]

private lemma component_neighbor_inj (x : V × Γ) :
    Set.InjOn Prod.fst ((derived A).neighborSet x) := by
  intro y hy z hz eq; have e := (neighbors A x.1 x.2).injective
    (show neighbors A x.1 x.2 ⟨y, hy⟩ = neighbors A x.1 x.2 ⟨z, hz⟩ from Subtype.ext eq)
  exact congrArg Subtype.val e

private lemma lap_edges_subset (p : G.Walk r r) (n : ℕ) : (laps p n).edges ⊆ p.edges := by
  induction n with
  | zero => simp [laps]
  | succ n ih =>
    intro e m; rw [laps, Walk.edges_append, List.mem_append] at m
    exact m.elim id (fun h => ih h)

private lemma mapped_circuit (p : G.Walk r r) (s : Γ) :
    (circuit A p s).map (proj A) = laps p (orderOf (net A p)) := by
  simp only [circuit, Walk.map_copy, map_lift]; rfl

/-- **Preimage edges of a simple base cycle for a finite sheet group.** At a vertex of
a lifted cycle, its incident cycle edges are precisely the derived edges whose
projections are edges of the given base cycle. Chords of the base graph are not silently
included. This establishes an edge as well as a vertex decomposition above the cycle.

Source: Dalfó et al., [§§2.1–2.2, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3), the local covering rule; the edge decomposition follows here from the two cycle neighbors. -/
public theorem cycle_edges [Finite Γ] (p : G.Walk r r) (hp : p.IsCycle) (s : Γ) {x y : V × Γ}
    (m : x ∈ cycleSet A p s) :
    (circuit A p s).toSubgraph.Adj x y ↔ (derived A).Adj x y ∧ p.toSubgraph.Adj x.1 y.1 := by
  classical
  let q := circuit A p s; have cyc : q.IsCycle := circuit_isCycle A p hp s
  let S := q.toSubgraph.neighborSet x; let T := p.toSubgraph.neighborSet x.1
  have sub : Prod.fst '' S ⊆ T := by
    rintro _ ⟨z, zm, rfl⟩
    have edge := Walk.adj_toSubgraph_iff_mem_edges.mp (show q.toSubgraph.Adj x z from zm)
    have projEdge : s(x.1, z.1) ∈ (q.map (proj A)).edges := by
      rw [Walk.edges_map]; exact List.mem_map.mpr ⟨s(x, z), edge, rfl⟩
    have eq : q.map (proj A) = laps p (orderOf (net A p)) := mapped_circuit ..
    have base : s(x.1, z.1) ∈ (laps p (orderOf (net A p))).edges := eq ▸ projEdge
    exact Walk.adj_toSubgraph_iff_mem_edges.mpr (lap_edges_subset p _ base)
  have inj := component_neighbor_inj A x
  have image : Prod.fst '' S = T := by
    apply Set.eq_of_subset_of_ncard_le sub _ (Walk.finite_neighborSet_toSubgraph p)
    have inz : x.1 ∈ p.support := (covers_cycle A p hp x).mp ⟨s, m⟩
    have subN : S ⊆ (derived A).neighborSet x := fun _ h => q.toSubgraph.adj_sub h
    have injS := inj.mono subN
    rw [injS.ncard_image]
    exact (hp.ncard_neighborSet_toSubgraph_eq_two inz).trans_le
      (cyc.ncard_neighborSet_toSubgraph_eq_two m).symm.le
  constructor
  · intro e; exact ⟨q.toSubgraph.adj_sub e, sub ⟨y, e, rfl⟩⟩
  · rintro ⟨e, base⟩; have ym : y.1 ∈ Prod.fst '' S := image.symm ▸ base
    obtain ⟨z, zm, eq⟩ := ym; exact (inj (q.toSubgraph.adj_sub zm) e eq) ▸ zm

end Cycles

/-- **Coordinate change at every base vertex.** For a vertex function `t`, the dart
label changes to `t(u)⁻¹ · α(u,v) · t(v)`. The factors must occur in this order even
when the sheets form a nonabelian group.

Source: Dalfó et al., [§§2.1–2.3, pp. 3–5](https://arxiv.org/pdf/1903.10776v2#page=3), right-action convention; the coordinate-change formula is derived here. -/
@[expose] public def gauge (t : V → Γ) : Assignment G Γ :=
  ⟨fun d => (t d.fst)⁻¹ * A.val d * t d.snd, fun d => by
    change (t d.snd)⁻¹ * A.val d.symm * t d.fst = _; rw [A.prop d]; group⟩

/-- **Switching the voltage coordinates preserves the cover.** Relabeling a vertex
`(u,s)` by `(u,s · t(u))` gives a graph isomorphism over the same base vertices.

Source: Dalfó et al., [§2.2, pp. 3–4](https://arxiv.org/pdf/1903.10776v2#page=3), cover equivalence; the explicit switching isomorphism is derived here. -/
@[expose] public def gaugeIso (t : V → Γ) : derived A ≃g derived (gauge A t) where
  toFun x := (x.1, x.2 * t x.1)
  invFun x := (x.1, x.2 * (t x.1)⁻¹)
  left_inv x := Prod.ext rfl (by simp)
  right_inv x := Prod.ext rfl (by simp)
  map_rel_iff' := by
    intro x y; constructor
    · rintro ⟨e, eq⟩; refine ⟨e, ?_⟩
      change y.2 * t y.1 = x.2 * t x.1 * ((t x.1)⁻¹ * label A e * t y.1) at eq
      exact mul_right_cancel (eq.trans (by group : _ = (x.2 * label A e) * t y.1))
    · rintro ⟨e, eq⟩; refine ⟨e, ?_⟩
      change y.2 * t y.1 = x.2 * t x.1 * ((t x.1)⁻¹ * label A e * t y.1)
      rw [eq]; group

/-- **An actual unique path lift, with free terminal sheet.** Prescribe only the starting
sheet and the projected base walk. The result packages the unique ending sheet and the
unique derived walk together, even when the base walk revisits vertices.

Source: Dalfó et al., [§2.2, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3), the local covering bijection; iterating it gives this walk formulation. -/
public theorem unique_lift {u v} (p : G.Walk u v) (s : Γ) :
    ∃! q : Σ t : Γ, (derived A).Walk (u, s) (v, t), q.2.map (proj A) = p := by
  refine ⟨⟨_, lift A p s⟩, map_lift .., ?_⟩
  rintro ⟨t, q⟩ eq; change q.map (proj A) = p at eq
  have endpt : t = s * net A p :=
    (endpoint A q).trans (congrArg (fun w : G.Walk u v => s * net A w) eq)
  subst t; congr 1; exact map_injective A _ _ (eq.trans (map_lift A p s).symm)

/-- **Supply labels on the increasing darts.** On a linearly ordered vertex set, use
the given label in the increasing direction and its inverse in the other direction.
Values on nonedges are ignored. This provides an executable interface for finite examples.

Source: Dalfó et al., [§2.1, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3), mutually inverse labels on pairs of opposite arcs. -/
@[expose] public def fromIncreasing (G : SimpleGraph V) [LinearOrder V] (b : V → V → Γ) :
    Assignment G Γ :=
  ⟨fun d => if d.fst < d.snd then b d.fst d.snd else (b d.snd d.fst)⁻¹, by
    intro d; change (if d.snd < d.fst then _ else _) = _; by_cases h : d.fst < d.snd
    · simp [h, not_lt.mpr h.le]
    · have j := lt_of_le_of_ne (le_of_not_gt h) d.adj.ne.symm; simp [h, j]⟩

/-- **Finite first-return computation.** Test positive lap counts up to the number of
sheets and take the least count whose voltage product is one. This computes a number in
the kernel, without requiring an executable implementation of abstract group order.

Source: Dalfó et al., [§2.1, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3), the sheet action; this bounded reference algorithm is derived here. -/
@[expose] public def firstReturn [Fintype Γ] [DecidableEq Γ] {r} (p : G.Walk r r) : ℕ := by
  let h := net A p; let F := (Finset.range (Fintype.card Γ + 1)).filter fun k => 0 < k ∧ h ^ k = 1
  have bound := Nat.lt_succ_of_le (orderOf_le_card_univ (x := h))
  exact F.min' ⟨orderOf h, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr bound, orderOf_pos h, pow_orderOf_eq_one h⟩⟩

/-- **Computed period equals element order.** The finite lap search returns exactly
the factor in both the cycle count and the cycle length, including the identity-voltage
case with period one.

Source: Dalfó et al., [§§2.1–2.3, pp. 3–5](https://arxiv.org/pdf/1903.10776v2#page=3); verification of the bounded algorithm follows from the order divisibility criterion. -/
public theorem firstReturn_eq [Fintype Γ] [DecidableEq Γ] {r} (p : G.Walk r r) :
    firstReturn A p = orderOf (net A p) := by
  let h := net A p; let F := (Finset.range (Fintype.card Γ + 1)).filter fun k => 0 < k ∧ h ^ k = 1
  have bound := Nat.lt_succ_of_le (orderOf_le_card_univ (x := h))
  have m : orderOf h ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr bound, orderOf_pos h, pow_orderOf_eq_one h⟩
  have b := Finset.mem_filter.mp (F.min'_mem ⟨_, m⟩)
  exact le_antisymm (F.min'_le _ m) (Nat.le_of_dvd b.2.1 (orderOf_dvd_iff_pow_eq_one.mpr b.2.2))

/-- **Membership in the local voltage subgroup.** Every element has a single closed
base walk as a witness; no separate formal word in a set of generators is needed.

Source: Dalfó et al., [§2.1, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3), based voltage products. -/
public theorem mem_localGroup (r : V) (h : Γ) :
    h ∈ localGroup A r ↔ ∃ p : G.Walk r r, net A p = h :=
  Iff.rfl

/-- **An ambient subgroup containing every dart label contains all local voltages.**
This gives an upper bound without assuming the single dart labels are themselves
voltages of rooted closed walks.

Source: Dalfó et al., [§2.1, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3), products along walks. -/
public theorem localGroup_le (r : V) (H : Subgroup Γ) (inside : ∀ d, A.val d ∈ H) :
    localGroup A r ≤ H := by
  have path {u v : V} (p : G.Walk u v) : net A p ∈ H := by
    induction p with
    | nil => exact H.one_mem
    | cons e p ih => exact H.mul_mem (inside ⟨_, e⟩) ih
  rintro _ ⟨p, rfl⟩; exact path p

/-- **The finite voltage projection is a local isomorphism.** In the library's graph
covering terminology, the same projection is a bijection on each single neighborhood.
It need not be a bijection on the entire vertex set.

Source: Dalfó et al., [§2.2, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3), local action of the covering projection. -/
public theorem projection_local [Fintype V] [Fintype Γ] :
    (derived A).IsLocalIsomorphism G (proj A) := by
  rintro ⟨u, s⟩; refine ⟨fun _ h => (proj A).map_rel h, component_neighbor_inj A _, ?_⟩
  intro v m; exact ⟨(v, s * label A m), ⟨m, rfl⟩, rfl⟩

/-- **Finite covering by projection.** With a finite base and finite sheet group, the
projection is a surjective local isomorphism, whether or not the derived graph is connected.

Source: Dalfó et al., [§2.2, p. 3](https://arxiv.org/pdf/1903.10776v2#page=3), covering projection. -/
public theorem covers [Fintype V] [Fintype Γ] : (derived A).Covers G :=
  ⟨proj A, projection_local A, fun v => ⟨(v, 1), rfl⟩⟩

end SimpleGraph.VoltageLift
