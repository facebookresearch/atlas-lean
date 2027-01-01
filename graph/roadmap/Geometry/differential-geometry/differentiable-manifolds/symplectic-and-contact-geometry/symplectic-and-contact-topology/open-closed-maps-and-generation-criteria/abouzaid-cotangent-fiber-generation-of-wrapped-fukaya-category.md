# Cotangent-fiber split-generation of the wrapped Fukaya category $\mathcal W(T^*Q)$

A single cotangent fiber $T^*_q Q$ split-generates the wrapped Fukaya category of the cotangent bundle $T^*Q$ of any closed smooth manifold $Q$, yielding a triangulated equivalence $D^\pi \mathcal W_b(T^*Q) \simeq D^\pi(\operatorname{Perf}\, C_{-*}(\Omega_q Q))$.

Let $Q$ be a closed connected smooth $n$-dimensional manifold ($n \ge 1$), let $q \in Q$, and let $b = \pi^* w_2(Q) \in H^2(T^*Q; \mathbb Z/2)$.

1. **Cotangent-fiber generation:** The open–closed string map restricted to the single cotangent fiber $T^*_q Q$,

$$
[\mathcal{OC}] : HH_{*-n}\bigl(CW^*_b(T^*_q Q)\bigr) \longrightarrow SH^*_b(T^*Q),
$$

is an isomorphism (identifying the Goodwillie–Jones isomorphism $HH_*(C_{-*}(\Omega_q Q)) \cong H_{-*}(LQ)$ in cohomological grading with the Abbondandolo–Schwarz isomorphism $SH^*_b(T^*Q) \cong H_{n-*}(LQ)$; the isomorphism property of $[\mathcal{OC}]$ follows from Ganatra's theorem once $T^*_q Q$ hits $\mathbf 1$), and in particular hits the unit $\mathbf 1 \in SH^0_b(T^*Q)$. By Abouzaid's split-generation criterion, $T^*_q Q$ split-generates $\mathcal W_b(T^*Q)$.

2. **Derived equivalence with based loop-space modules:** Combining split-generation by $T^*_q Q$ with Abouzaid's $A_\infty$-equivalence $CW^*_b(T^*_q Q) \simeq C_{-*}(\Omega_q Q)$ yields a triangulated equivalence

$$
D^\pi \mathcal W_b(T^*Q) \xrightarrow{\;\sim\;} D^\pi\bigl(\operatorname{Perf}\, C_{-*}(\Omega_q Q)\bigr),
$$

sending every closed exact Lagrangian brane $L \subset T^*Q$ to a finite-rank (perfect) $C_{-*}(\Omega_q Q)$-module whose underlying complex computes $HF^*_b(T^*_q Q, L)$.

## Depends on

- [Abouzaid's split-generation criterion](abouzaid-split-generation-criterion.md)
- [Abouzaid's $A_\infty$-equivalence $CW^*_b(T^*_q Q) \simeq C_{-*}(\Omega_q Q)$](abouzaid-a-infinity-equivalence-for-cotangent-fibers.md)
- [Quasi-equivalence invariance of $D^\pi(\mathcal A)$ and split-generation](../a-infinity-structures-and-homological-perturbation/quasi-equivalence-invariance-and-split-generation.md)

## Proof depends on

- [Abouzaid's split-generation criterion](abouzaid-split-generation-criterion.md)
- [Abouzaid's $A_\infty$-equivalence $CW^*_b(T^*_q Q) \simeq C_{-*}(\Omega_q Q)$](abouzaid-a-infinity-equivalence-for-cotangent-fibers.md)
- [Quasi-equivalence invariance of $D^\pi(\mathcal A)$ and split-generation](../a-infinity-structures-and-homological-perturbation/quasi-equivalence-invariance-and-split-generation.md)
- [Annulus comparison for the cotangent-fiber open–closed map](annulus-comparison-for-cotangent-fiber-open-closed-map.md)

## Expansion


An expansion of cotangent-fiber generation separates into:

- **Morse-theoretic model of the open–closed map on $T^*Q$:** relating the geometric open–closed map $HH_{*-n}(CW^*_b(T^*_q Q)) \to SH^*_b(T^*Q)$ to the classical map from Hochschild homology of $C_{-*}(\Omega_q Q)$ to $H_*(LQ)$ (Goodwillie–Jones / Loday cyclic bar model for free loops);
- **Non-vanishing on the fundamental class of $Q$:** proving that the image of $[\mathcal{OC}]$ contains the fundamental class $[Q] \in H_n(LQ) \cong SH^0_b(T^*Q)$ representing the unit $\mathbf 1$ by counting perturbed curves in a neighborhood of the constant loops;
- **Applying split-generation and Morita equivalence:** deducing $D^\pi \mathcal W_b(T^*Q) \simeq D^\pi(\operatorname{Perf}\, C_{-*}(\Omega_q Q))$ from Abouzaid's generation criterion and the $A_\infty$-equivalence $CW^*_b(T^*_q Q) \simeq C_{-*}(\Omega_q Q)$.

The [annulus comparison](annulus-comparison-for-cotangent-fiber-open-closed-map.md) supplies the signed chain homotopy in the first step for an oriented base. The free-loop homology identifications, the proof that open–closed hits the unit, and the split-generation and Morita deductions remain separate steps. For a nonorientable base, the free-loop comparison also requires the orientation-line twist described in Abouzaid’s *On the wrapped Fukaya category and based loops*, §5, Remark 5.1, p. 64.

## Sources

- M. Abouzaid, *A cotangent fibre generates the Fukaya category*, Adv. Math. 228 (2011), 894–939, Theorem 1.1 and Corollary 1.2, [doi:10.1016/j.aim.2011.06.007](https://doi.org/10.1016/j.aim.2011.06.007).
- M. Abouzaid, *On the wrapped Fukaya category and based loops*, J. Symplectic Geom. 10 (2012), 27–79, Theorem 1.1, [doi:10.4310/jsg.2012.v10.n1.a3](https://doi.org/10.4310/jsg.2012.v10.n1.a3).
- S. Ganatra, *Symplectic cohomology and duality for the wrapped Fukaya category*, Ph.D. thesis, MIT, 2012, Theorem 1.1, [hdl:1721.1/77781](https://dspace.mit.edu/handle/1721.1/77781).
