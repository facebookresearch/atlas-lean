/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Tree.Basic
public import Mathlib.Order.Lattice.Nat
import Lean.Elab.Tactic.Omega

/-!
# Duplication, loss and two-compartment reconciliation

Species edges have left/right addresses (`false`/`true`). A gene fork records the two
paths from the lowest common ancestor of its observed species to its children's lowest
common ancestors. In particular the paths either start in opposite directions or one is empty.
These are coordinates for the observed trees, not constraints on the species of events:
`History.branch` can place a duplication or copy transfer *above* the fork's LCA.

The proof bounds every history, including events in completely extinct side branches.
Conversely it constructs histories attaining the bound, keeping the genomes of all original
vertices fixed. Minimizing the fixed-labelling identity gives Lemma 4.
-/

@[expose] public section

namespace Phylogenetics.DLE

/-- A rooted binary species tree is an unlabelled `BinaryTree Unit`, with each species
identified by its leaf position.
Sources: Anselmetti et al. (2021), §2, doi:10.1093/bioinformatics/btab328. -/
abbrev SpeciesTree := BinaryTree Unit

/-- Join species subtrees `s,t`, putting `s` on the side indicated by `i` (`false` is left).
Sources: Anselmetti et al. (2021), §2 (ordered child notation). -/
def SpeciesTree.join (i : Bool) (s t : SpeciesTree) : SpeciesTree :=
  if i then .node () t s else .node () s t

/-- The paths from a gene fork's LCA to its two daughter LCAs. One daughter can be at the
fork LCA, or the paths start on opposite sides, with the given tails. Both paths may be empty.
Sources: Anselmetti et al. (2021), §2.1, LCA mapping of the optimal DL-reconciliation. -/
inductive Routes where
  | leftAt (rightPath : List Bool)
  | rightAt (leftPath : List Bool)
  | split (leftSide : Bool) (leftTail rightTail : List Bool)

/-- The full left daughter path, including the first species edge in the split case.
Sources: Anselmetti et al. (2021), §2.1, LCA mapping. -/
def Routes.left : Routes → List Bool
  | .leftAt _ => []
  | .rightAt p => p
  | .split i p _ => i :: p

/-- The full right daughter path, including the first species edge in the split case.
Sources: Anselmetti et al. (2021), §2.1, LCA mapping. -/
def Routes.right : Routes → List Bool
  | .leftAt p => p
  | .rightAt _ => []
  | .split i _ q => (!i) :: q

/-- The DL-duplication indicator is one exactly when a daughter LCA equals the parent LCA.
Sources: Anselmetti et al. (2021), §2.1. -/
def dup : Routes → ℕ
  | .split .. => 0
  | _ => 1

/-- The mandatory DL losses on both daughter paths exclude the first edge on each path
when the parent is a speciation; at a duplication both full path lengths count.
Sources: Anselmetti et al. (2021), Appendix A, Claim 1.2. -/
def losses : Routes → ℕ
  | .leftAt p | .rightAt p => p.length
  | .split _ p q => p.length + q.length

/-- A rooted binary gene tree in species-path coordinates. Leaves record their observed Boolean
compartment; forks record the paths to the daughter LCAs. `Fits` checks the species coordinates.
Sources: Anselmetti et al. (2021), §§2–2.1. -/
inductive GeneTree where
  | leaf (genome : Bool)
  | node (routes : Routes) (left right : GeneTree)

/-- `Fits s p t` says that the leaves of `t` occupy species leaves of `s` and their LCA has
address `p` in `s`. A descent prefixes the same edge to all leaf addresses. At a fork, either
one daughter has its LCA at the current vertex or the daughters lie in opposite subtrees.
Sources: Anselmetti et al. (2021), §§2–2.1, species labels and their LCA mapping. -/
inductive Fits : SpeciesTree → List Bool → GeneTree → Prop where
  | leaf {b} : Fits .nil [] (.leaf b)
  | descend {s p t} (i : Bool) (other : SpeciesTree) :
      Fits s p t → Fits (SpeciesTree.join i s other) (i :: p) t
  | leftAt {s l p r} : Fits s [] l → Fits s p r → Fits s [] (.node (.leftAt p) l r)
  | rightAt {s p l r} : Fits s p l → Fits s [] r → Fits s [] (.node (.rightAt p) l r)
  | split {s p l u q r} (i : Bool) : Fits s p l → Fits u q r →
      Fits (SpeciesTree.join i s u) [] (.node (.split i p q) l r)

/-- All extensions of the observed genome labels: there is no choice at a leaf, and one
Boolean choice at a fork together with the choices in its two subtrees.
Sources: Anselmetti et al. (2021), §3, binary assignments. -/
def GeneTree.Labels : GeneTree → Type
  | .leaf _ => Unit
  | .node _ l r => Bool × l.Labels × r.Labels

/-- The genome at the root of an assigned gene tree. At an original leaf it is the observed
genome in DLE mode and the dummy value `false` in genome-free DL mode.
Sources: Anselmetti et al. (2021), §§2.1–3. -/
def root (e : Bool) : (t : GeneTree) → t.Labels → Bool
  | .leaf b, _ => e && b
  | .node .., a => a.1

/-- The assignment of the dummy genome `false` to every internal vertex, used when the
DL model ignores genomes.
Sources: Anselmetti et al. (2021), §2.1, DL restriction. -/
def blank : (t : GeneTree) → t.Labels
  | .leaf _ => ()
  | .node _ l r => (false, blank l, blank r)

/-- The unit charge for a change between two compartments: zero for equality and one otherwise.
Sources: Anselmetti et al. (2021), §3, definition of Δ. -/
def change (b c : Bool) : ℕ := if b = c then 0 else 1

private theorem change_self (b : Bool) : change b b = 0 := by simp [change]

/-- In LCA coordinates, the classical DL cost counts one duplication when a daughter is
at the parent LCA, and one loss per species edge skipped along either daughter lineage.
Sources: Anselmetti et al. (2021), §2.1 and Appendix A, Claim 1.2. -/
def dlTreeCost : GeneTree → ℕ
  | .leaf _ => 0
  | .node k l r => losses k + dup k + dlTreeCost l + dlTreeCost r

/-- Sum of the truncated local changes over the tree, reading actual leaf genomes in DLE
mode and dummy leaf genomes in DL mode. Each fork discounts one change if it is a DL duplication.
Sources: Anselmetti et al. (2021), §3, definition of Δ. -/
def extra (e : Bool) : (t : GeneTree) → t.Labels → ℕ
  | .leaf _, _ => 0
  | .node k l r, (b, a, z) =>
    (change b (root e l a) + change b (root e r z) - dup k) + extra e l a + extra e r z

private def total (e : Bool) (t : GeneTree) (a : t.Labels) := dlTreeCost t + extra e t a

/-- With unit costs, the corrected Fitch score of an extension `a` sums, at each fork, the
number of daughter genomes unlike the parent, minus one (truncated at zero) if it is a DL
duplication. Leaves contribute zero. `false,true` are the two genomes of each species.
Sources: Anselmetti et al. (2021), §3, definition of Δ immediately before Lemma 4. -/
def fitchCost (t : GeneTree) (a : t.Labels) : ℕ := extra true t a

/-- A same-species fork preserves both daughter genomes in a duplication or, if transfers
are enabled (`e = true`), has different daughter genomes in a copy transfer.
Sources: Anselmetti et al. (2021), Definition 1 (Dup and EGTcopy). -/
def BranchGenomes (e b u v : Bool) : Prop := (u = b ∧ v = b) ∨ (e = true ∧ u ≠ v)

/-- A history with no observed descendant in species subtree `s`, starting in compartment
`b`, costs `n`. A loss leaf costs one, a speciation is free, and a duplication, copy or cut
costs one. `e = false` forbids transfers. This includes grafts on already extinct branches.
Sources: Anselmetti et al. (2021), §2 and Definition 1. -/
inductive Extinct (e : Bool) : SpeciesTree → Bool → ℕ → Prop where
  | loss {s b} : Extinct e s b 1
  | spe {s b n t m} : Extinct e s b n → Extinct e t b m → Extinct e (.node () s t) b (n + m)
  | branch {b u v s n m} : BranchGenomes e b u v → Extinct e s u n → Extinct e s v m →
      Extinct e s b (1 + n + m)
  | cut {s b n} : e = true → Extinct e s (!b) n → Extinct e s b (1 + n)

/-- Unit-cost event histories for a gene subtree `t` with assignment `a`. In `History e t a s
p b original n`, `s` is the current species subtree, `p` the path down to the observed LCA,
`b` the current genome, and `n` the cost. `original` distinguishes an original gene vertex
from a graft on its incoming edge. Speciation enters the two species daughters; duplication
and copy split inside the same species; a cut flips the genome. Either side of a grafted
binary event may be extinct. A two-survivor speciation necessarily has daughter LCAs in
opposite species subtrees, whereas a two-survivor duplication or copy may occur above the LCA.
In DL mode (`e = false`) transfers are forbidden and leaf compartments are ignored.
Sources: Anselmetti et al. (2021), §§2–2.1, Definition 1 and the following DL restriction. -/
inductive History (e : Bool) : (t : GeneTree) → t.Labels → SpeciesTree → List Bool →
    Bool → Bool → ℕ → Prop where
  | gene {g} : History e (.leaf g) () .nil [] (e && g) true 0
  | cut {t x s p b f n} : e = true → History e t x s p (!b) f n → History e t x s p b false (1 + n)
  | lossSpe {t x s p b f n w m} (i : Bool) : History e t x s p b f n → Extinct e w b m →
      History e t x (SpeciesTree.join i s w) (i :: p) b false (n + m)
  | lossBranch {b u v t x s p f n m} : BranchGenomes e b u v →
      History e t x s p u f n → Extinct e s v m →
      History e t x s p b false (1 + n + m)
  | spe {l a s p b f n r z w q g m} (i : Bool) : History e l a s p b f n → History e r z w q b g m →
      History e (.node (.split i p q) l r) (b, a, z) (SpeciesTree.join i s w) [] b true (n + m)
  | branch {b u v l a s f n r z g m} (k : Routes) (p : List Bool) : BranchGenomes e b u v →
      History e l a s (p ++ k.left) u f n → History e r z s (p ++ k.right) v g m →
      History e (.node k l r) (b, a, z) s p b true (1 + n + m)

private theorem extinct_pos {e s b n} (h : Extinct e s b n) : 0 < n := by
  induction h <;> omega

private theorem flipBound : ∀ b x, change b x ≤ 1 + change (!b) x := by decide

private theorem anyBound : ∀ b u x, change b x ≤ 1 + change u x := by decide

private theorem twoBound : ∀ e b u v x y, BranchGenomes e b u v →
    change b x + change b y ≤ 1 + change u x + change v y := by
  unfold BranchGenomes change
  decide

private theorem localBound (k : Routes) (b u v x y : Bool) {e : Bool}
    (h : BranchGenomes e b u v) :
    losses k + dup k + (change b x + change b y - dup k) ≤
      k.left.length + k.right.length + 1 + change u x + change v y := by
  have hb := twoBound e b u v x y h
  cases k <;> simp only [losses, dup, Routes.left, Routes.right, List.length_nil,
    List.length_cons] <;> omega

private theorem cutLower {p n c : ℕ} {b x : Bool}
    (h : p + change (!b) x + c ≤ n) : p + change b x + c ≤ 1 + n := by
  have := flipBound b x
  omega

private theorem graftLower {p n m c : ℕ} {b u x : Bool}
    (h : p + change u x + c ≤ n) : p + change b x + c ≤ 1 + n + m := by
  have := anyBound b u x
  omega

private theorem forkLower (k : Routes) (p : List Bool) {e b u v x y : Bool}
    {cl cr n m : ℕ} (h : BranchGenomes e b u v)
    (hl : (p ++ k.left).length + change u x + cl ≤ n)
    (hr : (p ++ k.right).length + change v y + cr ≤ m) :
    p.length + (losses k + dup k + (change b x + change b y - dup k)) + cl + cr ≤
      1 + n + m := by
  have := localBound k b u v x y h
  simp only [List.length_append] at hl hr
  omega

private theorem lower {e t a s p b f n} (h : History e t a s p b f n) :
    p.length + change b (root e t a) + total e t a ≤ n := by
  induction h with
  | gene => simp [root, change, total, dlTreeCost, extra]
  | cut he h ih => exact cutLower ih
  | lossSpe i h hd ih =>
    have hm := extinct_pos hd
    simp only [List.length_cons]
    omega
  | lossBranch hbr h hd ih => exact graftLower ih
  | spe i hl hr ihl ihr =>
    simp only [root, change_self, List.length_nil, Nat.zero_add, total, dlTreeCost,
      extra, losses, dup, Nat.sub_zero] at *
    omega
  | branch k p h hl hr ihl ihr =>
    have hb := forkLower k p h ihl ihr
    simp only [root, change_self, Nat.add_zero, total, dlTreeCost, extra] at *
    omega

private def Allowed (e b : Bool) : Prop := e = true ∨ b = false

private def Good (e : Bool) : (t : GeneTree) → t.Labels → Prop
  | .leaf _, _ => True
  | .node _ l r, (b, a, z) => Allowed e b ∧ Good e l a ∧ Good e r z

private theorem rootOK {e t a} (h : Good e t a) : Allowed e (root e t a) := by
  cases t with
  | leaf b => cases e <;> simp [root, Allowed]
  | node k l r => exact h.1

private theorem chooseFork : ∀ e b x y : Bool, Allowed e b → Allowed e x → Allowed e y →
    ∃ u v, Allowed e u ∧ Allowed e v ∧ BranchGenomes e b u v ∧
      change u x + change v y = change b x + change b y - 1 := by
  intro e b x y hb hx hy
  refine ⟨x, if b = x then y else b, hx, ?_⟩
  cases e <;> cases b <;> cases x <;> cases y <;> simp_all [Allowed, BranchGenomes, change]

private def Entry (e : Bool) (s : SpeciesTree) (p : List Bool) (t : GeneTree) : Prop :=
  ∀ a, Good e t a → ∀ b, Allowed e b →
    History e t a s p b (p.isEmpty && (b == root e t a))
      (p.length + change b (root e t a) + total e t a)

private theorem arrive {e t a s n} {x b : Bool} (hx : Allowed e x) (hb : Allowed e b)
    (h : History e t a s [] x true n) : History e t a s [] b (b == x) (change b x + n) := by
  by_cases heq : b = x
  · subst b
    simpa [change] using h
  · have he : e = true := by rcases hb with he | hb <;> rcases hx with he' | hx <;> simp_all
    have hf : (!b) = x := by cases b <;> cases x <;> simp_all
    have h' : History e t a s [] (!b) true n := hf.symm ▸ h
    have step := History.cut (b := b) he h'
    have hbeq : (b == x) = false := by cases b <;> cases x <;> simp_all
    simpa [heq, change, hbeq] using step

private theorem branchEntry {e s l r} (k : Routes) (hd : dup k = 1)
    (hs : losses k = k.left.length + k.right.length)
    (hl : Entry e s k.left l) (hr : Entry e s k.right r) :
    Entry e s [] (.node k l r) := by
  rintro ⟨b, a, z⟩ ⟨hb, ha, hz⟩ c hc
  obtain ⟨u, v, hu, hv, hbr, hm⟩ := chooseFork e b _ _ hb (rootOK ha) (rootOK hz)
  have step := History.branch k [] hbr (hl a ha u hu) (hr z hz v hv)
  have eqcost : 1 + (k.left.length + change u (root e l a) + total e l a) +
      (k.right.length + change v (root e r z) + total e r z) =
      total e (.node k l r) (b, a, z) := by
    simp only [total, dlTreeCost, extra, hd, hs]
    omega
  rw [eqcost] at step
  simpa [root] using arrive hb hc step

private theorem upper {s p t} (h : Fits s p t) (e : Bool) : Entry e s p t := by
  induction h with
  | @leaf g =>
    rintro ⟨⟩ _ b hb
    simpa [root, total, dlTreeCost, extra] using
      arrive (rootOK (e := e) (t := .leaf g) (a := ()) trivial) hb (History.gene (g := g))
  | descend i other h ih =>
    intro a ha b hb
    have hh := History.lossSpe i (ih a ha b hb) (Extinct.loss (s := other))
    convert hh using 1 <;> simp
    omega
  | leftAt hl hr ihl ihr =>
    exact branchEntry (.leftAt _) rfl (by simp [losses, Routes.left, Routes.right]) ihl ihr
  | rightAt hl hr ihl ihr =>
    exact branchEntry (.rightAt _) rfl (by simp [losses, Routes.left, Routes.right]) ihl ihr
  | split i hl hr ihl ihr =>
    rintro ⟨b, a, z⟩ ⟨hb, ha, hz⟩ c hc
    have hh := History.spe i (ihl a ha b hb) (ihr z hz b hb)
    simp only [List.isEmpty_nil, Bool.true_and, List.length_nil, Nat.zero_add, root]
    apply arrive hb hc
    convert hh using 1
    simp only [total, dlTreeCost, extra, losses, dup, Nat.sub_zero]
    omega

/-- A gene family with observed LCA at address `p` in `s` may originate at `s` itself, or in
any successive child on that path; `q` is the remaining path from the chosen species `u`.
Sources: Anselmetti et al. (2021), §2.1, Definition 1. -/
inductive StartsAt : SpeciesTree → List Bool → SpeciesTree → List Bool → Prop where
  | here {s p} : StartsAt s p s p
  | descend {s p u q} (i : Bool) (other : SpeciesTree) : StartsAt s p u q →
      StartsAt (SpeciesTree.join i s other) (i :: p) u q

/-- A reconciliation starts at an original vertex, either at the species root or in a daughter
subtree containing all observed species. Skipping a species above the gene root costs nothing;
grafts are permitted only on gene edges. `e` selects the DL or DLE event alphabet and `n`
counts non-speciation events. The original root keeps its assigned genome.
Sources: Anselmetti et al. (2021), §2 (extensions) and Definition 1. -/
def Reconciliation (e : Bool) (t : GeneTree) (a : t.Labels) (s : SpeciesTree)
    (p : List Bool) (n : ℕ) : Prop :=
  ∃ u q, StartsAt s p u q ∧ History e t a u q (root e t a) true n

private theorem recLower {e t a s p n} (h : Reconciliation e t a s p n) : total e t a ≤ n := by
  obtain ⟨u, q, _, hh⟩ := h
  have := lower hh
  omega

private theorem origin {s p t} (h : Fits s p t) : ∃ u, StartsAt s p u [] ∧ Fits u [] t := by
  cases p with
  | nil => exact ⟨s, .here, h⟩
  | cons i p =>
    cases h with
    | descend _ other h =>
      obtain ⟨u, hh, hf⟩ := origin h
      exact ⟨u, .descend _ other hh, hf⟩
termination_by p.length

private theorem attains {s p t e} (h : Fits s p t) (a : t.Labels) (ha : Good e t a) :
    Reconciliation e t a s p (total e t a) := by
  obtain ⟨u, hu, hf⟩ := origin h
  refine ⟨u, [], hu, ?_⟩
  simpa [change_self] using upper hf e a ha (root e t a) (rootOK ha)

private theorem goodTrue (t : GeneTree) (a : t.Labels) : Good true t a := by
  induction t with
  | leaf => trivial
  | node k l r hl hr => exact ⟨Or.inl rfl, hl _, hr _⟩

private theorem blankGood (t : GeneTree) : Good false t (blank t) := by
  induction t with
  | leaf => trivial
  | node k l r hl hr => exact ⟨Or.inr rfl, hl, hr⟩

private theorem blankRoot (t : GeneTree) : root false t (blank t) = false := by cases t <;> rfl

private theorem blankExtra (t : GeneTree) : extra false t (blank t) = 0 := by
  induction t with
  | leaf => rfl
  | node k l r hl hr => simp [blank, extra, blankRoot, change_self, hl, hr]

/-- Classical unit DL-distance: the least cost of a reconciliation of gene tree `t` into species
tree `s` with observed LCA at `p`, forgetting genomes and using only speciation, duplication
and loss. As a natural infimum it is zero for an empty feasible set; `Fits s p t` excludes this.
Sources: Anselmetti et al. (2021), §2.1, DL-distance. -/
noncomputable def dlDistance (s : SpeciesTree) (p : List Bool) (t : GeneTree) : ℕ :=
  sInf {n | Reconciliation false t (blank t) s p n}

/-- Unit DLE-distance: minimize over all assignments at original forks and all reconciliations
in `s` allowing duplication, loss, copy transfer and cut transfer at unit cost and speciation
at zero cost. `p` locates the observed LCA; an empty feasible set has natural infimum zero.
Sources: Anselmetti et al. (2021), Definition 1 and §2.1, DLE-distance. -/
noncomputable def dleDistance (s : SpeciesTree) (p : List Bool) (t : GeneTree) : ℕ :=
  sInf {n | ∃ a, Reconciliation true t a s p n}

/-- The minimum corrected Fitch score over all internal Boolean assignments, with every leaf
fixed to its observed genome. Every finite rooted binary gene tree has at least one assignment.
Sources: Anselmetti et al. (2021), §3, Lemma 4. -/
noncomputable def minimumFitchCost (t : GeneTree) : ℕ := sInf (Set.range (fitchCost t))

/-- Every assignment extending the given two-compartment observations bounds the minimum
corrected Fitch score from above.
Sources: Anselmetti et al. (2021), §3, minimization in Lemma 4. -/
theorem minimumFitchCost_le (t : GeneTree) (a : t.Labels) : minimumFitchCost t ≤ fitchCost t a :=
  Nat.sInf_le (s := Set.range (fitchCost t)) ⟨a, rfl⟩

/-- For a rooted binary species tree `s` and a rooted binary gene tree `t` whose observed
species fit `s` with LCA address `p`, the unit DL-distance equals the LCA duplication/loss count.
Sources: Anselmetti et al. (2021), §2.1 (optimal DL-reconciliation), Appendix A, Claim 1.2. -/
theorem dlDistance_eq {s p t} (h : Fits s p t) : dlDistance s p t = dlTreeCost t := by
  have hz : total false t (blank t) = dlTreeCost t := by simp [total, blankExtra]
  have hh := attains h (blank t) (blankGood t)
  rw [hz] at hh
  apply Nat.le_antisymm (Nat.sInf_le (s := {n | Reconciliation false t (blank t) s p n}) hh)
  rw [← hz]
  exact recLower (Nat.sInf_mem (s := {n | Reconciliation false t (blank t) s p n}) ⟨_, hh⟩)

/-- **DLE-distance decomposition.** For a rooted binary species tree `s` and a rooted binary
gene tree `t` whose species labels fit `s` with observed LCA at `p`, fix a Boolean genome at
each leaf. With speciation free and duplication, loss, copy transfer and cut transfer each
costing one, the minimum reconciliation cost is the classical DL-distance plus the minimum
corrected Fitch score over all internal genome assignments.
Sources: Anselmetti et al. (2021), §3, Lemma 4, doi:10.1093/bioinformatics/btab328. -/
theorem dleDistance_eq_dlDistance_add_minimumFitchCost {s p t} (h : Fits s p t) :
    dleDistance s p t = dlDistance s p t + minimumFitchCost t := by
  rw [dlDistance_eq h]
  obtain ⟨a, ha⟩ : minimumFitchCost t ∈ Set.range (fitchCost t) :=
    Nat.sInf_mem ⟨_, blank t, rfl⟩
  have hh := attains h a (goodTrue t a)
  change Reconciliation true t a s p (dlTreeCost t + fitchCost t a) at hh
  rw [ha] at hh
  let costs := {n | ∃ z, Reconciliation true t z s p n}
  have hex : costs.Nonempty := ⟨_, a, hh⟩
  apply Nat.le_antisymm (Nat.sInf_le (s := costs) ⟨a, hh⟩)
  obtain ⟨z, hz⟩ := Nat.sInf_mem hex
  exact (Nat.add_le_add_left (minimumFitchCost_le t z) _).trans (recLower hz)

end Phylogenetics.DLE
