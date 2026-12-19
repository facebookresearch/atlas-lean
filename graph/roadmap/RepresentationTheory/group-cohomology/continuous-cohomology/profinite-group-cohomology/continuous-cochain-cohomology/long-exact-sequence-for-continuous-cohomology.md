# The long exact sequence of continuous cohomology

Let $G$ be a locally compact topological group (Neukirch–Schmidt–Wingberg state it for profinite $G$), let $k$ be
a ring with a topology, and let

$$
0 \longrightarrow A \xrightarrow{\ \alpha\ } B \xrightarrow{\ \beta\ } C \longrightarrow 0
$$

be a short complex of topological representations of $G$ over $k$ such that $\alpha$ is a topological embedding (it
is injective and the topology of $A$ is induced by that of $B$), the complex is exact at $B$, $\beta$ has a
continuous section, a continuous map $s \colon C \to B$ with $\beta \circ s = \mathrm{id}_C$, not necessarily
additive, and the action map $G \times B \to B$ is jointly continuous. Then there are connecting homomorphisms
$\delta \colon H^n_{\mathrm{cts}}(G, C) \to H^{n+1}_{\mathrm{cts}}(G, A)$ of the underlying $k$-modules of
[continuous cohomology](continuous-cohomology.md), and the sequence of $k$-modules

$$
0 \to A^G \to B^G \to C^G \xrightarrow{\delta} H^1_{\mathrm{cts}}(G, A) \to \cdots \to H^n_{\mathrm{cts}}(G, A)
\to H^n_{\mathrm{cts}}(G, B) \to H^n_{\mathrm{cts}}(G, C) \xrightarrow{\delta} H^{n+1}_{\mathrm{cts}}(G, A) \to \cdots
$$

is exact, where $A^G$, $B^G$, $C^G$ are the $G$-invariants, the maps $A^G \to B^G \to C^G$ are the restrictions of
$\alpha$ and $\beta$, and $C^G \to H^1_{\mathrm{cts}}(G, A)$ is $\delta$ in degree $0$ after the identification of
$H^0_{\mathrm{cts}}(G, C)$ with $C^G$.

## Depends on

- [Continuous cohomology](continuous-cohomology.md), for $H^n_{\mathrm{cts}}(G, -)$

## Proof depends on

- [Continuous cohomology](continuous-cohomology.md), for the cochain complexes: the hypotheses make
  $0 \to C^\bullet_{\mathrm{cts}}(G, A) \to C^\bullet_{\mathrm{cts}}(G, B) \to C^\bullet_{\mathrm{cts}}(G, C) \to 0$ exact,
  the section lifting continuous cochains, and the snake lemma applies as for discrete modules

## Sources

- J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic edition, version 2.3
  (May 2020), <https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/>: Chapter II, §7, Lemma (2.7.2) and the note
  after it, p. 137.
