/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Basic

/-!
# Simple types over the tree sort

Higher-order recursion schemes are typed by the simple types over a single base type, the tree
sort. These are CSLib's simple types `Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty` over a
one-element type of base types.

## Main definitions

* `Cslib.Automata.RecursionSchemes.SimpleType`: the simple types over the tree sort.
-/

public section

namespace Cslib.Automata.RecursionSchemes

/-- **Simple types over the tree sort.** Fix one base type $\iota$, called the tree sort. The
simple types over $\iota$ are the finite expressions formed by the following rules: $\iota$ is a
type, and if $\sigma$ and $\tau$ are types then $\sigma \to \tau$ is a type. Here they are CSLib's
simple types `Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty Unit` over the one-element type `Unit`
of base types: $\iota$ is `Ty.base ()`, and $\sigma \to \tau$ is `Ty.arrow σ τ`, written `σ ⤳ τ`.
That notation associates to the right, so `σ ⤳ τ ⤳ ρ` is `σ ⤳ (τ ⤳ ρ)`, just as
$\sigma \to \tau \to \rho$ abbreviates $\sigma \to (\tau \to \rho)$.

Source: [J. Jochems, *Reducing Higher-Order Recursion Scheme Equivalence to Coinductive
Higher-Order Constrained Horn Clauses* (Sections 2.1.1 and 2.2.1, pp. 38 and
41)][jochems2021reducing] (not read; unverified). -/
abbrev SimpleType : Type := Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty Unit

end Cslib.Automata.RecursionSchemes
