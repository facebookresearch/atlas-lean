/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
public import CSLibExt.Computability.Complexity.QuantumGates.GateAction
public import Mathlib.Algebra.Field.ZMod
import CSLibExt.Computability.Complexity.PolynomialEncoding.FixedLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# Toffoli programs

A *Toffoli program* is a list of definitions $(c, [(a_1, b_1), \dots, (a_k, b_k)])$ of a target
wire $c$ by pairs of source wires. Its gate list applies, for each definition in turn, the
five-gate Toffoli lists with controls $a_i$, $b_i$ and target $c$. When every pair consists of two
different wires below the target, the gate list permutes the computational basis states
(`exists_perm_programGates`), and the bits of the image of a basis state are those of `runDefs`,
which adds $\sum_i f(a_i) f(b_i)$ modulo $2$ to the bit $f(c)$. When, moreover, the targets
increase strictly along the program, the final bits satisfy the defining equations of the program
(`runDefs_of_forall_ne`, `runDefs_of_mem`). The gate list is generated from the program in
polynomial time (`polyRaw_programGates`).

Source: derived here; the action of the five-gate Toffoli list is
`Cslib.Complexity.Classes.QuantumGates.applyCircuit_toffoliGates`.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QuantumGates

set_option autoImplicit false

/-! ### Gate lists that permute the basis states -/

/-- **Gate lists acting as a permutation of the basis.** A gate list $G$ on $N$ qubits acts as the
permutation $\sigma$ of the basis indices when, for every state vector $\psi$ and every index $s$,
the amplitude at $\sigma(s)$ after applying $G$ to $\psi$ is $\psi(s)$. -/
def ActsAsPerm (N : ℕ) (G : List QGate) (σ : Equiv.Perm (Fin (2 ^ N))) : Prop :=
  ∀ (ψ : Fin (2 ^ N) → ℂ) (s : Fin (2 ^ N)), applyCircuit N G ψ (σ s) = ψ s

theorem ActsAsPerm.nil (N : ℕ) : ActsAsPerm N [] 1 := fun _ _ => rfl

-- Concatenation composes the permutations.
theorem ActsAsPerm.append {N : ℕ} {G G' : List QGate} {σ σ' : Equiv.Perm (Fin (2 ^ N))}
    (h : ActsAsPerm N G σ) (h' : ActsAsPerm N G' σ') : ActsAsPerm N (G ++ G') (σ' * σ) :=
  fun ψ s => by rw [applyCircuit_append, Equiv.Perm.mul_apply, h', h]

-- The basis state of `s` goes to the basis state of `σ s`.
theorem ActsAsPerm.apply_single {N : ℕ} {G : List QGate} {σ : Equiv.Perm (Fin (2 ^ N))}
    (h : ActsAsPerm N G σ) (s : Fin (2 ^ N)) :
    applyCircuit N G (Pi.single s 1) = Pi.single (σ s) 1 := by
  funext t
  obtain ⟨t, rfl⟩ := σ.surjective t
  rw [h, Pi.single_apply, Pi.single_apply]
  simp only [σ.injective.eq_iff]

-- Weighted sums of squared amplitudes after the permutation.
theorem ActsAsPerm.sum_normSq {N : ℕ} {G : List QGate} {σ : Equiv.Perm (Fin (2 ^ N))}
    (h : ActsAsPerm N G σ) (w : Fin (2 ^ N) → ℝ) (ψ : Fin (2 ^ N) → ℂ) :
    ∑ s, w s * Complex.normSq (applyCircuit N G ψ s) = ∑ t, w (σ t) * Complex.normSq (ψ t) := by
  rw [← Equiv.sum_comp σ]
  simp only [h ψ]

/-! ### Bits of basis indices -/

/-- **Bits of a basis index modulo $2$.** Bit $q$ of the natural number $s$, as an element of
$\mathbb{Z}/2$. -/
def wireBits (s q : ℕ) : ZMod 2 := ((qBit q s).val : ZMod 2)

theorem wireBits_eq_ite (s q : ℕ) : wireBits s q = if qBit q s = 1 then 1 else 0 := by
  unfold wireBits
  generalize qBit q s = b
  revert b
  decide

theorem wireBits_eq_one_iff (s q : ℕ) : wireBits s q = 1 ↔ qBit q s = 1 := by
  rw [wireBits_eq_ite]
  split_ifs with h <;> simp [h]

theorem wireBits_eq_iff {s t q r : ℕ} : wireBits s q = wireBits t r ↔ qBit q s = qBit r t := by
  unfold wireBits
  generalize qBit q s = b
  generalize qBit r t = c
  revert b c
  decide

theorem wireBits_flipBit {N q : ℕ} (hq : q < N) (s : Fin (2 ^ N)) :
    wireBits (flipBit N q s).val = Function.update (wireBits s.val) q (wireBits s.val q + 1) := by
  funext k
  by_cases hk : k = q
  · subst hk
    rw [Function.update_self, wireBits, wireBits, qBit_flipBit_self hq]
    generalize qBit k s.val = b
    revert b
    decide
  · rw [Function.update_of_ne hk, wireBits, wireBits, qBit_flipBit_of_ne hk]

-- The NOT gate on wire `q` adds `1` modulo `2` to bit `q`.
theorem exists_perm_xGate {N q p : ℕ} (hqp : q ≠ p) (hq : q < N) (hp : p < N) :
    ∃ σ, ActsAsPerm N [embeddedGate xGate q p] σ ∧
      ∀ s : Fin (2 ^ N), wireBits (σ s).val =
        Function.update (wireBits s.val) q (wireBits s.val q + 1) :=
  ⟨⟨flipBit N q, flipBit N q, flipBit_flipBit N q, flipBit_flipBit N q⟩, fun ψ s => by
    change applyGate N (embeddedGate xGate q p) ψ (flipBit N q s) = ψ s
    rw [applyGate_embeddedGate_xGate hqp hq hp, flipBit_flipBit], fun s => wireBits_flipBit hq s⟩

/-! ### Programs -/

/-- **Definition of a wire.** A target wire together with a list of pairs of source wires. -/
abbrev WireDef := ℕ × List (ℕ × ℕ)

/-- **Adding one product to a wire.** For a wire $c$, an assignment $f$ of bits to wires and a pair
$(a, b)$ of wires, the assignment that agrees with $f$ except that wire $c$ holds
$f(c) + f(a) f(b)$ modulo $2$. -/
def addProduct (c : ℕ) (f : ℕ → ZMod 2) (p : ℕ × ℕ) : ℕ → ZMod 2 :=
  Function.update f c (f c + f p.1 * f p.2)

/-- **Effect of a program on bits.** Process the definitions in order; a definition of $c$ by the
pairs $(a_i, b_i)$ adds the products $f(a_i) f(b_i)$ to the bit of wire $c$, one after the other,
modulo $2$. -/
def runDefs (D : List WireDef) (f : ℕ → ZMod 2) : ℕ → ZMod 2 :=
  D.foldl (fun f d => d.2.foldl (addProduct d.1) f) f

/-- **Gate list of a program.** For each definition in turn and each of its pairs $(a, b)$, the
five-gate Toffoli list with controls $a$, $b$ and the target of the definition. -/
def programGates (D : List WireDef) : List QGate :=
  D.flatMap fun d => d.2.flatMap fun p => toffoliGates p.1 p.2 d.1

/-- **Valid definitions.** On $N$ wires, a definition is valid when its target is below $N$ and
each of its pairs consists of two different wires below the target. -/
def WireDef.Valid (N : ℕ) (d : WireDef) : Prop :=
  d.1 < N ∧ ∀ p ∈ d.2, p.1 ≠ p.2 ∧ p.1 < d.1 ∧ p.2 < d.1

-- The gates of a program whose definitions are valid are well formed.
theorem programGates_wellFormed {N : ℕ} {D : List WireDef} (hD : ∀ d ∈ D, d.Valid N) :
    ∀ g ∈ programGates D, QGateWellFormed N g := by
  intro g hg
  obtain ⟨d, hd, hg⟩ := List.mem_flatMap.mp hg
  obtain ⟨p, hp, hg⟩ := List.mem_flatMap.mp hg
  obtain ⟨hc, hs⟩ := hD d hd
  obtain ⟨hne, h1, h2⟩ := hs p hp
  exact toffoliGates_wellFormed hne h1.ne h2.ne (h1.trans hc) (h2.trans hc) hc g hg

private theorem exists_perm_toffoliGates {N a b c : ℕ} (hab : a ≠ b) (hac : a < c) (hbc : b < c)
    (hc : c < N) : ∃ σ, ActsAsPerm N (toffoliGates a b c) σ ∧
      ∀ s : Fin (2 ^ N), wireBits (σ s).val = addProduct c (wireBits s.val) (a, b) := by
  refine ⟨toffoliEquiv N a b c hac.ne hbc.ne, fun ψ s => ?_, fun s => ?_⟩
  · rw [applyCircuit_toffoliGates hab hac.ne hbc.ne (hac.trans hc) (hbc.trans hc) hc,
      toffoliPerm, toffoliEquiv_apply, toffoliIndex_toffoliIndex hac.ne hbc.ne]
  · rw [toffoliEquiv_apply, toffoliIndex, addProduct]
    by_cases h : qBit a s.val = 1 ∧ qBit b s.val = 1
    · rw [ite_eq_left h, wireBits_flipBit hc, wireBits_eq_ite s.val a, wireBits_eq_ite s.val b,
        ite_eq_left h.1, ite_eq_left h.2, mul_one]
    · have h0 : wireBits s.val a * wireBits s.val b = 0 := by
        rw [wireBits_eq_ite, wireBits_eq_ite, ite_zero_mul_ite_zero, ite_eq_right h]
      rw [ite_eq_right h, h0, add_zero, Function.update_eq_self]

private theorem exists_perm_foldl {ι : Type} {N : ℕ} {G : ι → List QGate}
    {F : (ℕ → ZMod 2) → ι → ℕ → ZMod 2} (L : List ι)
    (h : ∀ i ∈ L, ∃ σ, ActsAsPerm N (G i) σ ∧
      ∀ s : Fin (2 ^ N), wireBits (σ s).val = F (wireBits s.val) i) :
    ∃ σ, ActsAsPerm N (L.flatMap G) σ ∧
      ∀ s : Fin (2 ^ N), wireBits (σ s).val = L.foldl F (wireBits s.val) := by
  induction L with
  | nil => exact ⟨1, ActsAsPerm.nil N, fun _ => rfl⟩
  | cons i L ih =>
    obtain ⟨σ, h1, h2⟩ := h i List.mem_cons_self
    obtain ⟨τ, h3, h4⟩ := ih fun j hj => h j (List.mem_cons_of_mem i hj)
    exact ⟨τ * σ, h1.append h3, fun s => by
      rw [Equiv.Perm.mul_apply, h4, h2, List.foldl_cons]⟩

/-- **A Toffoli program permutes the basis states.** If every definition of a program is valid on
$N$ wires, then its gate list acts as a permutation of the basis indices, and the bits of the
image of an index are those obtained by running the program on the bits of the index.

Source: derived here. -/
theorem exists_perm_programGates {N : ℕ} {D : List WireDef} (hD : ∀ d ∈ D, d.Valid N) :
    ∃ σ, ActsAsPerm N (programGates D) σ ∧
      ∀ s : Fin (2 ^ N), wireBits (σ s).val = runDefs D (wireBits s.val) :=
  exists_perm_foldl D fun d hd => exists_perm_foldl d.2 fun p hp => by
    obtain ⟨hc, hs⟩ := hD d hd
    obtain ⟨hne, h1, h2⟩ := hs p hp
    exact exists_perm_toffoliGates hne h1 h2 hc

/-! ### The defining equations of a program -/

private theorem foldl_addProduct_of_ne {c q : ℕ} (hq : c ≠ q) (S : List (ℕ × ℕ)) :
    ∀ f : ℕ → ZMod 2, S.foldl (addProduct c) f q = f q := by
  induction S with
  | nil => exact fun _ => rfl
  | cons p S ih => exact fun f => (ih _).trans (Function.update_of_ne hq.symm _ _)

private theorem foldl_addProduct_self (c : ℕ) (S : List (ℕ × ℕ))
    (hS : ∀ p ∈ S, p.1 < c ∧ p.2 < c) :
    ∀ f : ℕ → ZMod 2, S.foldl (addProduct c) f c = f c + (S.map fun p => f p.1 * f p.2).sum := by
  induction S with
  | nil => simp
  | cons p S ih =>
    intro f
    have hS' := fun q hq => hS q (List.mem_cons_of_mem p hq)
    have hm : (S.map fun q => addProduct c f p q.1 * addProduct c f p q.2) =
        S.map fun q => f q.1 * f q.2 := List.map_congr_left fun q hq => by
      simp only [addProduct, Function.update_of_ne (hS' q hq).1.ne,
        Function.update_of_ne (hS' q hq).2.ne]
    rw [List.foldl_cons, ih hS', hm, List.map_cons, List.sum_cons, addProduct,
      Function.update_self, add_assoc]

-- Running a program does not change the bit of a wire that is not a target.
theorem runDefs_of_forall_ne {D : List WireDef} {q : ℕ} (hq : ∀ d ∈ D, d.1 ≠ q)
    (f : ℕ → ZMod 2) : runDefs D f q = f q := by
  induction D generalizing f with
  | nil => rfl
  | cons d D ih =>
    exact (ih (fun e he => hq e (List.mem_cons_of_mem d he)) _).trans
      (foldl_addProduct_of_ne (hq d List.mem_cons_self) d.2 f)

/-- **Defining equations of a program.** Suppose that the sources of each definition are below its
target and that the targets increase strictly along the program. Then, after running the program,
the bit of the target $c$ of a definition by the pairs $(a_i, b_i)$ is its initial bit plus
$\sum_i F(a_i) F(b_i)$ modulo $2$, where $F$ denotes the final bits.

Source: derived here. -/
theorem runDefs_of_mem {D : List WireDef} (hD : ∀ d ∈ D, ∀ p ∈ d.2, p.1 < d.1 ∧ p.2 < d.1)
    (hlt : (D.map Prod.fst).Pairwise (· < ·)) (f : ℕ → ZMod 2) {d : WireDef} (hd : d ∈ D) :
    runDefs D f d.1 =
      f d.1 + (d.2.map fun p => runDefs D f p.1 * runDefs D f p.2).sum := by
  induction D generalizing f with
  | nil => simp at hd
  | cons e D ih =>
    rw [List.map_cons, List.pairwise_cons] at hlt
    have hgt : ∀ e' ∈ D, e.1 < e'.1 := fun e' he' => hlt.1 _ (List.mem_map_of_mem he')
    have he := hD e List.mem_cons_self
    change runDefs D (e.2.foldl (addProduct e.1) f) d.1 = f d.1 + (d.2.map fun p =>
      runDefs D (e.2.foldl (addProduct e.1) f) p.1 *
        runDefs D (e.2.foldl (addProduct e.1) f) p.2).sum
    rcases List.mem_cons.mp hd with rfl | hd
    · have hlow : ∀ q < d.1, runDefs D (d.2.foldl (addProduct d.1) f) q = f q := fun q hq => by
        rw [runDefs_of_forall_ne fun e' he' => (hq.trans (hgt e' he')).ne',
          foldl_addProduct_of_ne hq.ne']
      rw [runDefs_of_forall_ne fun e' he' => (hgt e' he').ne', foldl_addProduct_self _ _ he]
      congr 2
      exact List.map_congr_left fun p hp => by rw [hlow _ (he p hp).1, hlow _ (he p hp).2]
    · rw [ih (fun e' he' => hD e' (List.mem_cons_of_mem e he')) hlt.2 _ hd,
        foldl_addProduct_of_ne (hgt d hd).ne]

/-! ### Generation in polynomial time -/

open Cslib.Complexity.PolynomialEncoding

private theorem polyRaw_controlled {α : Type} [MetaMathlibExt.BitstringEncoding α]
    (U : Matrix (Fin 2) (Fin 2) GRat) {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => controlledGate U (f a) (g a) :=
  PolyRaw.ifProp (P := fun a => f a < g a) (PolyRaw.comp (PolyRaw.pair hf hg) PolyRaw.natLt)
    (PolyRaw.pair hf (PolyRaw.pair hg (PolyRaw.const (entriesOf (ctrlLow U)))))
    (PolyRaw.pair hg (PolyRaw.pair hf (PolyRaw.const (entriesOf (ctrlHigh U)))))

/-- **The gate list of a Toffoli program is raw polynomial-time in the program.**

Source: derived here. -/
theorem polyRaw_programGates : PolyRaw programGates := by
  -- The context of one product is the definition together with the pair of sources.
  have ha : PolyRaw fun p : WireDef × (ℕ × ℕ) => p.2.1 := PolyRaw.snd_fst
  have hb : PolyRaw fun p : WireDef × (ℕ × ℕ) => p.2.2 := PolyRaw.snd_snd
  have hc : PolyRaw fun p : WireDef × (ℕ × ℕ) => p.1.1 := PolyRaw.comp_fst PolyRaw.fst
  have hT : PolyRaw fun p : WireDef × (ℕ × ℕ) => toffoliGates p.2.1 p.2.2 p.1.1 := by
    unfold toffoliGates
    exact PolyRaw.cons (polyRaw_controlled vGate hb hc) (PolyRaw.cons
      (polyRaw_controlled xGate ha hb) (PolyRaw.cons (polyRaw_controlled vDagGate hb hc)
        (PolyRaw.cons (polyRaw_controlled xGate ha hb)
          (PolyRaw.singleton (polyRaw_controlled vGate ha hc)))))
  have hsnd : PolyRaw fun d : WireDef => d.2 := PolyRaw.snd
  have hd : PolyRaw fun d : WireDef => d.2.flatMap fun p => toffoliGates p.1 p.2 d.1 := by
    refine PolyRaw.listFlatMap (h := fun d : WireDef => d.2)
      (f := fun (d : WireDef) p => toffoliGates p.1 p.2 d.1) hsnd ?_
    exact hT
  have hd' : PolyRaw fun q : List WireDef × WireDef =>
      q.2.2.flatMap fun p => toffoliGates p.1 p.2 q.2.1 :=
    PolyRaw.comp (f := Prod.snd) PolyRaw.snd hd
  exact PolyRaw.listFlatMap (h := fun D : List WireDef => D)
    (f := fun _ d => d.2.flatMap fun p => toffoliGates p.1 p.2 d.1) PolyRaw.id hd'

end Cslib.Complexity.Classes.QuantumGates
