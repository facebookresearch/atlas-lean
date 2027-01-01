/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Consumer.DemandUniqueness
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Supply-chain economy and exogenous network equilibrium

Firms `0, 1, …, n` are `Fin (n + 1)`: firms `1, …, n` produce intermediate goods and firm `0`
produces the final good. An edge `(i, j)` of a production network runs from supplier `j` to
customer `i`. Contracts are network-contingent two-part tariffs, agreed by generalized Nash
bargaining, and an exogenous network equilibrium gives prices, transfers and quantities for every
subnetwork of a given network. The wage and the price of the final good are both `1`.

Source: D. Acemoglu and A. Tahbaz-Salehi, "The Macroeconomics of Supply Chain Disruptions",
Review of Economic Studies 92(2), 656–695 (2025), §2, pp. 661–664, and §3.1, Definition 1 and
market clearing, p. 665.
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Economics.SupplyChain

open MathlibExt.Economics.Consumer (StrictQuasiconcaveOn)

/-- **Supply-chain economy.** Firms are `Fin (n + 1)`. For a firm `i` and an input set
`I`, `F i I a L X` is the output of firm `i` producing with inputs `I`, productivity parameters
`a ∈ ℝ^d`, labour `L` and input quantities `X : I → ℝ`, and `A i I` are the productivity
parameters of that technology. A link from supplier `j` to customer `i` requires fixed costs
`c i j ≥ 0` paid by `i` and `s i j ≥ 0` paid by `j`, in units of the final good. The household
supplies `L` units of labour inelastically and has a strictly increasing utility `U` of its
consumption of the final good; `θ i > 0` is firm `i`'s bargaining power. Each technology:

* at the assigned parameters `A i I`, is strictly quasi-concave in the inputs `(L, X)`
  on bundles with `L > 0` and `X ≥ 0`;
* has constant returns to scale: `F i I a (r * L) (r • X) = r * F i I a L X` for `r ≥ 0`;
* is increasing (monotone) and continuous jointly in the parameters, labour and inputs;
* has labour essential: `F i I a 0 X = 0`.

Every firm can produce with labour alone, and the final good producer's labour-only technology
is `F 0 ∅ (A 0 ∅) L₀ = L₀` for `L₀ ≥ 0`.

Source: D. Acemoglu and A. Tahbaz-Salehi, "The Macroeconomics of Supply Chain Disruptions",
Review of Economic Studies 92(2), 656–695 (2025), §2: technologies (1) and their assumptions,
pp. 661–662; relationship-specific fixed costs, the household and its utility, p. 662; bargaining
powers, p. 664. The source assumes `F i` strictly quasi-concave in inputs (p. 661) together with
labour essential, `F i (…, 0, …) = 0`, which forces `F i ≡ 0` on the face `L = 0`, so strict
quasi-concavity is taken where `L > 0`. Parameters in `ℝ^d`, nonnegative input quantities and
"increasing" as monotone are chosen here. -/
structure SupplyChainEconomy (n d : ℕ) where
  F : (i : Fin (n + 1)) → (I : Finset (Fin (n + 1))) → (Fin d → ℝ) → ℝ → (I → ℝ) → ℝ
  A : Fin (n + 1) → Finset (Fin (n + 1)) → Fin d → ℝ
  c : Fin (n + 1) → Fin (n + 1) → ℝ
  s : Fin (n + 1) → Fin (n + 1) → ℝ
  L : ℝ
  θ : Fin (n + 1) → ℝ
  U : ℝ → ℝ
  strictQuasiconcave : ∀ (i : Fin (n + 1)) (I : Finset (Fin (n + 1))),
    StrictQuasiconcaveOn {z : ℝ × (I → ℝ) | 0 < z.1 ∧ 0 ≤ z.2} (fun z => F i I (A i I) z.1 z.2)
  constantReturns : ∀ (i : Fin (n + 1)) (I : Finset (Fin (n + 1))) (a : Fin d → ℝ)
    (r L₀ : ℝ) (X : I → ℝ), 0 ≤ r → F i I a (r * L₀) (r • X) = r * F i I a L₀ X
  monotone : ∀ (i : Fin (n + 1)) (I : Finset (Fin (n + 1))),
    Monotone (fun q : (Fin d → ℝ) × ℝ × (I → ℝ) => F i I q.1 q.2.1 q.2.2)
  continuous : ∀ (i : Fin (n + 1)) (I : Finset (Fin (n + 1))),
    Continuous (fun q : (Fin d → ℝ) × ℝ × (I → ℝ) => F i I q.1 q.2.1 q.2.2)
  laborEssential : ∀ (i : Fin (n + 1)) (I : Finset (Fin (n + 1))) (a : Fin d → ℝ)
    (X : I → ℝ), F i I a 0 X = 0
  laborAlone : ∀ (i : Fin (n + 1)) (L₀ : ℝ), 0 < L₀ → 0 < F i ∅ (A i ∅) L₀ (fun _ => 0)
  finalLaborAlone : ∀ L₀ : ℝ, 0 ≤ L₀ → F 0 ∅ (A 0 ∅) L₀ (fun _ => 0) = L₀
  c_nonneg : ∀ i j : Fin (n + 1), 0 ≤ c i j
  s_nonneg : ∀ i j : Fin (n + 1), 0 ≤ s i j
  θ_pos : ∀ i : Fin (n + 1), 0 < θ i
  U_strictMono : StrictMono U

variable {n d : ℕ}

/-- **Production network.** A finite set `G` of edges `(i, j)`, each from a supplier `j` in
`{1, …, n}` to a customer `i ≠ j`.

Source: D. Acemoglu and A. Tahbaz-Salehi, "The Macroeconomics of Supply Chain Disruptions",
Review of Economic Studies 92(2), 656–695 (2025), §2, input sets in (1), p. 661, and the
production network, pp. 662–663. -/
def IsNetwork (G : Finset (Fin (n + 1) × Fin (n + 1))) : Prop :=
  ∀ e ∈ G, e.2 ≠ 0 ∧ e.2 ≠ e.1

/-- **Contracts.** For each edge `(i, j)`, a two-part tariff: the unit price `p i j` at which `j`
delivers as many units as `i` demands, and the lump-sum transfer `t i j` from `i` to `j`.

Source: D. Acemoglu and A. Tahbaz-Salehi, "The Macroeconomics of Supply Chain Disruptions",
Review of Economic Studies 92(2), 656–695 (2025), §2, pairwise contracts, p. 663. -/
abbrev Contracts (n : ℕ) := Fin (n + 1) × Fin (n + 1) → ℝ × ℝ

/-- **Allocation.** Input quantities `x (i, j)` bought by `i` from `j`, outputs `y i`, labour
inputs `lab i` and the household's consumption `Y` of the final good.

Source: D. Acemoglu and A. Tahbaz-Salehi, "The Macroeconomics of Supply Chain Disruptions",
Review of Economic Studies 92(2), 656–695 (2025), §3.1, Definition 1, p. 665. -/
structure Allocation (n : ℕ) where
  x : Fin (n + 1) × Fin (n + 1) → ℝ
  y : Fin (n + 1) → ℝ
  lab : Fin (n + 1) → ℝ
  Y : ℝ

/-- **Gross profit (3).** Firm `i`'s revenue from its customers in `G` at the contracted prices
(for the final good producer, its whole output `y 0` at price `1`), minus its spending on inputs
and on labour at wage `1`, plus the transfers from its customers, minus the transfers to its
suppliers.

Source: D. Acemoglu and A. Tahbaz-Salehi, "The Macroeconomics of Supply Chain Disruptions",
Review of Economic Studies 92(2), 656–695 (2025), §2, equation (3) and the final good producer,
p. 663; `w = P = 1`, p. 662; the final good producer's revenue on its whole output `y₀(G̃)`, in the
appendix computation of its profit, p. 685. -/
noncomputable def grossProfit (G : Finset (Fin (n + 1) × Fin (n + 1))) (κ : Contracts n)
    (α : Allocation n) (i : Fin (n + 1)) : ℝ :=
  (if i = 0 then α.y 0 else ∑ e ∈ G.filter (fun e => e.2 = i), (κ e).1 * α.x e)
    - ∑ e ∈ G.filter (fun e => e.1 = i), (κ e).1 * α.x e - α.lab i
    + ∑ e ∈ G.filter (fun e => e.2 = i), (κ e).2 - ∑ e ∈ G.filter (fun e => e.1 = i), (κ e).2

/-- **Net profit (2).** Gross profit minus the fixed costs `c i j` of firm `i`'s links to its
suppliers `j` and `s k i` of its links to its customers `k` in `G`.

Source: D. Acemoglu and A. Tahbaz-Salehi, "The Macroeconomics of Supply Chain Disruptions",
Review of Economic Studies 92(2), 656–695 (2025), §2, equation (2), p. 663. -/
noncomputable def netProfit (E : SupplyChainEconomy n d) (G : Finset (Fin (n + 1) × Fin (n + 1)))
    (κ : Contracts n) (α : Allocation n) (i : Fin (n + 1)) : ℝ :=
  grossProfit G κ α i - ∑ e ∈ G.filter (fun e => e.1 = i), E.c e.1 e.2
    - ∑ e ∈ G.filter (fun e => e.2 = i), E.s e.1 e.2

/-- **Cost minimization.** Firm `i` meets its output obligation `y i` at least cost: it uses a
technology `I` whose inputs form a subset of its suppliers in `G`, labour `lab i ≥ 0` and quantities
`x (i, j) ≥ 0` that vanish off `I`, with output at least `y i`, and no other such plan costs less
at wage `1` and the contracted prices.

Source: D. Acemoglu and A. Tahbaz-Salehi, "The Macroeconomics of Supply Chain Disruptions",
Review of Economic Studies 92(2), 656–695 (2025), §3.1, Definition 1(i), p. 665; technologies
available only on links in the network, pp. 662–663. -/
def CostMinimizing (E : SupplyChainEconomy n d) (G : Finset (Fin (n + 1) × Fin (n + 1)))
    (κ : Contracts n) (α : Allocation n) (i : Fin (n + 1)) : Prop :=
  ∃ I : Finset (Fin (n + 1)), (∀ j ∈ I, (i, j) ∈ G) ∧ 0 ≤ α.lab i ∧ (∀ j, 0 ≤ α.x (i, j)) ∧
    (∀ j, j ∉ I → α.x (i, j) = 0) ∧
    α.y i ≤ E.F i I (E.A i I) (α.lab i) (fun j : I => α.x (i, j.1)) ∧
    ∀ (I' : Finset (Fin (n + 1))) (L' : ℝ) (X' : Fin (n + 1) → ℝ),
      (∀ j ∈ I', (i, j) ∈ G) → 0 ≤ L' → (∀ j, 0 ≤ X' j) → (∀ j, j ∉ I' → X' j = 0) →
      α.y i ≤ E.F i I' (E.A i I') L' (fun j : I' => X' j.1) →
      α.lab i + ∑ e ∈ G.filter (fun e => e.1 = i), (κ e).1 * α.x e ≤
        L' + ∑ e ∈ G.filter (fun e => e.1 = i), (κ e).1 * X' e.2

/-- **Household optimization.** The household's consumption `Y` of the final good is nonnegative
and meets its budget constraint `Y = L + ∑ i, φ i`, where `φ i` is firm `i`'s net profit. The
constraint is an equality, so this is the only consumption it allows. With consumption
nonnegative, no outcome exists when the fixed costs exceed what the economy can produce, as the
source notes.

Source: D. Acemoglu and A. Tahbaz-Salehi, "The Macroeconomics of Supply Chain Disruptions",
Review of Economic Studies 92(2), 656–695 (2025), §2, the budget constraint with `w = P = 1`,
p. 662, §3.1, Definition 1(i), p. 665, and §3.2, the remark that no exogenous network equilibrium
exists when the fixed costs exceed the total output the economy can produce, p. 666. -/
def HouseholdOptimal (E : SupplyChainEconomy n d) (G : Finset (Fin (n + 1) × Fin (n + 1)))
    (κ : Contracts n) (α : Allocation n) : Prop :=
  0 ≤ α.Y ∧ α.Y = E.L + ∑ i, netProfit E G κ α i

/-- **Market clearing.** Each intermediate good `j ≠ 0` is used as an input by its customers,
`y j = ∑_{(i, j) ∈ G} x (i, j)`; the final good covers consumption and all fixed costs,
`y 0 = Y + ∑_{(i, j) ∈ G} (c i j + s i j)`; and labour supply equals labour demand.

Source: D. Acemoglu and A. Tahbaz-Salehi, "The Macroeconomics of Supply Chain Disruptions",
Review of Economic Studies 92(2), 656–695 (2025), §3.1, Definition 1(ii) and the market-clearing
conditions, p. 665. -/
def MarketsClear (E : SupplyChainEconomy n d) (G : Finset (Fin (n + 1) × Fin (n + 1)))
    (α : Allocation n) : Prop :=
  (∀ j : Fin (n + 1), j ≠ 0 → α.y j = ∑ e ∈ G.filter (fun e => e.2 = j), α.x e) ∧
    α.y 0 = α.Y + ∑ e ∈ G, (E.c e.1 e.2 + E.s e.1 e.2) ∧
    E.L = ∑ i, α.lab i

/-- **Outcome under given contracts.** Conditions (i) and (ii) of Definition 1 in network `G`:
every firm minimizes costs, the household optimizes, and markets clear.

Source: D. Acemoglu and A. Tahbaz-Salehi, "The Macroeconomics of Supply Chain Disruptions",
Review of Economic Studies 92(2), 656–695 (2025), §3.1, Definition 1(i)–(ii), p. 665. -/
def IsOutcome (E : SupplyChainEconomy n d) (G : Finset (Fin (n + 1) × Fin (n + 1)))
    (κ : Contracts n) (α : Allocation n) : Prop :=
  (∀ i, CostMinimizing E G κ α i) ∧ HouseholdOptimal E G κ α ∧ MarketsClear E G α

/-- **Nash bargaining over each link.** Let `κs` and `αs` give contracts and allocations for each
network. For every edge `e = (i, j)` of `G`, with disagreement profits `πᵢ(G ∖ {e})` and
`πⱼ(G ∖ {e})` taken from `G.erase e`, the contract `κs G e` is individually rational and maximizes
the generalized Nash product `(πᵢ(G) − πᵢ(G ∖ {e})) ^ θᵢ * (πⱼ(G) − πⱼ(G ∖ {e})) ^ θⱼ` over the
individually rational contracts, all other contracts in `G` given. The profits at a candidate
contract are those of every allocation that satisfies conditions (i) and (ii) under the contracts
with that edge's contract replaced.

Source: D. Acemoglu and A. Tahbaz-Salehi, "The Macroeconomics of Supply Chain Disruptions",
Review of Economic Studies 92(2), 656–695 (2025), §2, Nash bargaining (4) and individually rational
outcomes (5), p. 664, and the contracts of a network without a link, p. 663; §3.1,
Definition 1(iii), p. 665. Evaluating candidate contracts at every such allocation is chosen
here. -/
def Bargained (E : SupplyChainEconomy n d)
    (κs : Finset (Fin (n + 1) × Fin (n + 1)) → Contracts n)
    (αs : Finset (Fin (n + 1) × Fin (n + 1)) → Allocation n)
    (G : Finset (Fin (n + 1) × Fin (n + 1))) : Prop :=
  ∀ e ∈ G,
    let dᵢ := grossProfit (G.erase e) (κs (G.erase e)) (αs (G.erase e)) e.1
    let dⱼ := grossProfit (G.erase e) (κs (G.erase e)) (αs (G.erase e)) e.2
    dᵢ ≤ grossProfit G (κs G) (αs G) e.1 ∧ dⱼ ≤ grossProfit G (κs G) (αs G) e.2 ∧
      ∀ (q : ℝ × ℝ) (α' : Allocation n),
        IsOutcome E G (Function.update (κs G) e q) α' →
        dᵢ ≤ grossProfit G (Function.update (κs G) e q) α' e.1 →
        dⱼ ≤ grossProfit G (Function.update (κs G) e q) α' e.2 →
        (grossProfit G (Function.update (κs G) e q) α' e.1 - dᵢ) ^ E.θ e.1 *
            (grossProfit G (Function.update (κs G) e q) α' e.2 - dⱼ) ^ E.θ e.2 ≤
          (grossProfit G (κs G) (αs G) e.1 - dᵢ) ^ E.θ e.1 *
            (grossProfit G (κs G) (αs G) e.2 - dⱼ) ^ E.θ e.2

/-- **Exogenous network equilibrium.** Given a production network `G`, a collection of contracts
`κs G̃` and allocations `αs G̃` for all subnetworks `G̃ ⊆ G` such that, for every `G̃ ⊆ G`, firms
minimize costs and the household optimizes at the contracts of `G̃` (condition (i)), markets clear
(condition (ii)), and each contract on a link of `G̃` solves the Nash bargaining problem in `G̃`
given all other contracts (condition (iii)).

Source: D. Acemoglu and A. Tahbaz-Salehi, "The Macroeconomics of Supply Chain Disruptions",
Review of Economic Studies 92(2), 656–695 (2025), §3.1, Definition 1, p. 665. -/
def IsExogenousNetworkEquilibrium (E : SupplyChainEconomy n d)
    (G : Finset (Fin (n + 1) × Fin (n + 1)))
    (κs : Finset (Fin (n + 1) × Fin (n + 1)) → Contracts n)
    (αs : Finset (Fin (n + 1) × Fin (n + 1)) → Allocation n) : Prop :=
  IsNetwork G ∧ ∀ G' ⊆ G, IsOutcome E G' (κs G') (αs G') ∧ Bargained E κs αs G'

end Domains.Economics.SupplyChain
