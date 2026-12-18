/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Degree-guarded transitivity and grid clauses
-/
module

public import CSLibExt.Logics.Modal.StandardTranslation
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Logic.DegreeGuardedTransGridWanted

open FirstOrder FirstOrder.Language

def frameVar {m : ℕ} (i : Fin m) : Cslib.Modal.frameLanguage.Term (Empty ⊕ Fin m) :=
  Term.var (Sum.inr i)

def frameRel {m : ℕ} (i j : Fin m) : Cslib.Modal.frameLanguage.BoundedFormula Empty m :=
  BoundedFormula.rel Cslib.Modal.FrameRelations.relR ![frameVar i, frameVar j]

def frameDiseq {m : ℕ} (i j : Fin m) : Cslib.Modal.frameLanguage.BoundedFormula Empty m :=
  ((frameVar i) =' (frameVar j)).imp ⊥

def degGe (n : ℕ) {m : ℕ} (w : Fin m) (s : Fin n → Fin m) :
    Cslib.Modal.frameLanguage.BoundedFormula Empty m :=
  let edges := List.foldr (fun a acc => frameRel w (s a) ⊓ acc) ⊤ (List.finRange n)
  let pairs := List.filter (fun p : Fin n × Fin n => decide (p.1 < p.2))
    (List.product (List.finRange n) (List.finRange n))
  let diseqs := List.foldr (fun p acc => frameDiseq (s p.1) (s p.2) ⊓ acc) ⊤ pairs
  edges ⊓ diseqs

def ramifiedAt {m : ℕ} (x : Fin m) (s : Fin 7 → Fin m) :
    Cslib.Modal.frameLanguage.BoundedFormula Empty m :=
  degGe 7 x s

def transClause : Cslib.Modal.frameLanguage.BoundedFormula Empty 10 :=
  let x : Fin 10 := 0
  let y : Fin 10 := 1
  let z : Fin 10 := 2
  let s : Fin 7 → Fin 10 := fun a => ⟨3 + a.val, by have := a.isLt; omega⟩
  ((ramifiedAt x s ⊓ frameRel x y) ⊓ frameRel y z).imp (frameRel x z)

def gridClause : Cslib.Modal.frameLanguage.BoundedFormula Empty 12 :=
  let x : Fin 12 := 0
  let y : Fin 12 := 1
  let u : Fin 12 := 2
  let z : Fin 12 := 3
  let t : Fin 2 → Fin 12 := fun a => ⟨4 + a.val, by have := a.isLt; omega⟩
  let v : Fin 4 → Fin 12 := fun a => ⟨6 + a.val, by have := a.isLt; omega⟩
  let w : Fin 2 → Fin 12 := fun a => ⟨10 + a.val, by have := a.isLt; omega⟩
  let ante := ((((frameRel x y ⊓ frameRel x u) ⊓ frameRel u z) ⊓ degGe 2 x t) ⊓
    degGe 4 u v) ⊓ degGe 2 z w
  ante.imp (frameRel y z ⊔ frameRel x z)

/-- **Degree-guarded transitivity and grid clauses.** In the first-order language of Kripke
frames `Cslib.Modal.frameLanguage` (equality and one binary relation $R$), write $xRy$ for
$R(x, y)$. With fresh witness variables $s_1, \ldots, s_n$ for each occurrence, the
quantifier-free abbreviation $\deg_{\ge n}(w)$ is
$\bigwedge_{a=1}^n wRs_a \wedge \bigwedge_{1\le a<b\le n} s_a\ne s_b$.
A world is *ramified* if it has at least seven distinct $R$-successors. The shared
quantifier-free clauses $T$ (the transitivity matrix $\Gamma^{\mathrm{trans}}_i$) and $G$
(the grid matrix $\Gamma^{\mathrm{grid}}_i$), for both $i=1$ and $i=2$, are
$T := (\deg_{\ge 7}(x)\wedge xRy\wedge yRz)\to xRz$ and
$G := (xRy\wedge xRu\wedge uRz\wedge \deg_{\ge 2}(x)\wedge \deg_{\ge 4}(u)\wedge
\deg_{\ge 2}(z))\to (yRz\vee xRz)$.
In the frame sentences that use these matrices, the free variables, including the witness
variables, are universally quantified. This is the pair $(T, G)$: `transClause` is $T$ as a
`Cslib.Modal.frameLanguage`-formula with free variables $x$, $y$, $z$ and seven witnesses,
and `gridClause` is $G$ with free variables $x$, $y$, $u$, $z$ and two, four and two fresh
witnesses for the occurrences at $x$, $u$ and $z$.
Source: J. Michaliszyn, J. Otop and P. Witkowski, "Satisfiability vs. Finite Satisfiability
in Elementary Modal Logics", GandALF 2012, EPTCS 96 (2012), 141-154,
https://doi.org/10.4204/EPTCS.96.11, §2 (p. 144, degree abbreviation and ramification),
§4.1 (p. 147) and §5.1 (p. 150). -/
public def_wanted degreeGuardedClauses :
    { p : Cslib.Modal.frameLanguage.BoundedFormula Empty 10 ×
        Cslib.Modal.frameLanguage.BoundedFormula Empty 12 //
      p.1 = transClause ∧ p.2 = gridClause }

end MathlibExt.Logic.DegreeGuardedTransGridWanted
