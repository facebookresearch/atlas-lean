/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.CountingCookLevin.GenPre

/-!
# Counting Cook–Levin: the uniqueness clauses as a polynomial-time map

`extraOf P n` is the family of uniqueness clauses for input length $n$ and generator parameters
$P$; `isPolyTime_extraOf` says that $x \mapsto$ its dense encoding for $n = |x|$ is
polynomial-time, by running the generator as a component of `Host.reduction`.
-/

@[expose] public section

namespace Cslib.Complexity.CountingCookLevin.Gen

open MetaMathlibExt MetaMathlibExt.TM2Program Cslib.Complexity.DenseSAT Turing Function
open Cslib.Complexity.CookLevin
open Cslib.Complexity.CookLevin.Family (Layout)
open Cslib.Complexity.CookLevin.CounterView (SK SΓ st)
open Cslib.Complexity.CookLevin.Precompute (IsPoly hornT coeffs powB mOf TOf)
open Cslib.Complexity.CookLevin.Situation (capH)

/-- **Uniqueness clauses for an input length.** For generator parameters $P$ and $n \in \mathbb{N}$,
the uniqueness clauses of the layout of $P$ for the number $A_0$ of (label, state) codes and the
input stack $k_0$ of $P$, at bounds $T = (m + c)^e$ and $H = m + (T + 1) d + 1$, where
$m = n + 1 + p(n)$, for the input prefix length $n + 1$ and the certificate length $p(n)$. -/
noncomputable def extraOf (P : Par) (n : ℕ) : CNF :=
  extra P.L P.A0 P.k0 (P.T n) (P.H n) (n + 1) (P.p.eval n)

theorem preF_main (P : Par) (n : ℕ) :
    MainOK P (P.T n) (P.H n) (n + 1) (P.p.eval n) (preF P n) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

theorem layOK (P : Par) (hA : P.A0 ≤ P.L.A) (hk : P.k0 < P.L.KK) (hg : 0 < P.L.g) (n : ℕ) :
    LayOK P (P.H n) (n + 1) (P.p.eval n) :=
  ⟨hA, hk, hg, by simp only [Par.H, capH, mOf]; omega⟩

-- Step budget of the whole generator. For parameters $P$ whose layout has label/state block size
-- $A$, $K$ stacks and $g$ symbol codes, and $n \in \mathbb{N}$, with $T$ = `P.T n`, $H$ = `P.H n`
-- and $W = A + K H g$: $\mathrm{preB}(P, n) + \mathrm{mainB}((T + 1) W, T, W, K H, g, A - A_0, A_0,
-- p(n))$.
noncomputable def genB (P : Par) (n : ℕ) : ℕ :=
  preB P n + mainB (P.L.numVars (P.T n) (P.H n)) (P.T n) (P.L.rowW (P.H n)) (P.L.KK * P.H n)
    P.L.g P.N P.A0 (P.p.eval n)

theorem gen_run (P : Par) (hA : P.A0 ≤ P.L.A) (hk : P.k0 < P.L.KK) (hg : 0 < P.L.g) (n : ℕ)
    (o : List Bool) :
    RunLe (prog P) (genB P n) ⟨some (.pre .p1), false, st (F0 n) o⟩
      ⟨some .done, false, st (preF P n) (encodeCNF (extraOf P n) ++ o)⟩ :=
  (pre_run n o).trans (main_run (preF_main P n) (layOK P hA hk hg n) o false)

theorem genB_poly (P : Par) : IsPoly (genB P) := by
  unfold genB preB mainB certB rowB cellB clB Layout.numVars Layout.rowW Par.T Par.H
  simp only [TOf, mOf, capH, powB]
  generalize P.N = N
  generalize P.L.g = g
  generalize P.L.A = A
  generalize P.L.KK = KK
  generalize P.A0 = A0
  generalize P.k0 = k0
  generalize P.c = c
  generalize P.e = e
  generalize P.d = d
  repeat' first
    | exact IsPoly.hornT _ (IsPoly.const 0)
    | exact IsPoly.eval _
    | with_reducible exact IsPoly.const _
    | with_reducible exact IsPoly.id
    | with_reducible apply IsPoly.add
    | with_reducible apply IsPoly.mul
    | with_reducible apply IsPoly.pow

-- The generator as a component machine. For parameters $P$, the component of `Host` with the stacks
-- and alphabets of the counter view of the counters `CK` (Boolean symbols on the output stack, the
-- unit symbol on each counter stack), the labels `Lab P`, the program `prog P` and the list of all
-- its stacks.
noncomputable abbrev comp (P : Par) : Host.Comp where
  K := SK CK
  Γ := SΓ CK
  finΓ := fun k => match k with
    | .out => inferInstanceAs (Fintype Bool)
    | .c _ => inferInstanceAs (Fintype Unit)
  L := Lab P
  prog := prog P
  ks := (Finset.univ : Finset (SK CK)).toList
  ks_nodup := Finset.nodup_toList _
  mem_ks := fun k => Finset.mem_toList.2 (Finset.mem_univ k)

/-- **The uniqueness clauses are emitted in polynomial time.** Let $P$ be generator parameters
with $A_0 \le A$, $k_0 < K$ and $g > 0$ for its layout of label/state block size $A$, $K$ stacks
and $g$ symbol codes. Then the map sending a bit string $x$ to the dense encoding of the uniqueness
clauses of $P$ for the input length $|x|$ is polynomial-time. -/
theorem isPolyTime_extraOf (P : Par) (hA : P.A0 ≤ P.L.A) (hk : P.k0 < P.L.KK)
    (hg : 0 < P.L.g) :
    ComplexityTheory.IsPolyTime (fun x : List Bool => encodeCNF (extraOf P x.length)) := by
  obtain ⟨q, hq⟩ := genB_poly P
  apply Host.isPolyTime_reduction (c := comp P) (cX := SK.c CK.N) (cO := SK.out)
    (gX := fun _ => ()) (start := GL.pre .p1) (done := GL.done) (Equiv.refl Bool) _ q rfl
  intro x
  have hs : (update (fun _ => []) (SK.c CK.N) (x.map fun _ => ()) : ∀ k, List (SΓ CK k)) =
      st (F0 x.length) [] := by
    funext k
    rcases k with _ | z
    · rfl
    · cases z <;> simp [st, F0]
  refine ⟨false, st (preF P x.length) (encodeCNF (extraOf P x.length) ++ []), ?_, ?_⟩
  · rw [hs]
    exact (gen_run P hA hk hg x.length []).mono (hq _).le
  · simp [st]

end Cslib.Complexity.CountingCookLevin.Gen
