# Inertia characters in a tower

Let $A \to B \to C$ be local homomorphisms of discrete
valuation rings, with $A \to C$ their composite, such that $B$ is a torsion-free $A$-module and
$C$ is a torsion-free $B$-module. Write $\iota \colon B \to C$ for the middle map,
$\mathfrak{m}_B$ and $\mathfrak{m}_C$ for the maximal ideals of $B$ and $C$, and $k_B$ and $k_C$
for their residue fields. Let groups $G$ and $H$ act on $C$ and on $B$ by ring automorphisms, and
let $\varphi \colon G \to H$ be a group homomorphism with $g(\iota(b)) = \iota(\varphi(g)(b))$
for all $g \in G$ and $b \in B$. Let $G_0 \subseteq G$ be the inertia group of $\mathfrak{m}_C$,
made of the $\sigma$ with $\sigma(x) - x \in \mathfrak{m}_C$ for all $x \in C$, and
$H_0 \subseteq H$ that of $\mathfrak{m}_B$. Let $\varpi_B$ and $\varpi_C$ be uniformizers of $B$
and $C$; for $\tau \in H_0$ let $\theta^B_0(\tau) \in k_B^\times$ be the residue of the unit
$\tau(\varpi_B)/\varpi_B$ of $B$, and define $\theta^C_0$ on $G_0$ in the same way with
$\varpi_C$. Then for every $\sigma \in G_0$, whose image $\varphi(\sigma)$ lies in $H_0$,

$$\bar\iota\bigl(\theta^B_0(\varphi(\sigma))\bigr) = \theta^C_0(\sigma)^{e(C/A)/e(B/A)}$$

in $k_C$, where $\bar\iota \colon k_B \to k_C$ is the map induced by $\iota$, and $e(C/A)$ and
$e(B/A)$ are the ramification indices of $\mathfrak{m}_C$ and $\mathfrak{m}_B$ over $A$.

## Sources

- the Stacks Project, Lemma 15.114.11 (Tag 0BU7) and its proof, for a discrete valuation ring $A$ with fraction field $K$, finite Galois extensions $M \supseteq L \supseteq K$ and the integral closures of $A$ in $M$ and in $L$: if $\sigma'$ lies in the inertia group of a maximal ideal of the closure in $M$ and $\sigma$ is its restriction to $L$, the character of $\sigma$ is the character of $\sigma'$ raised to the power $e'/e$, where $e'$ and $e$ are the ramification indices over $A$ of the two localized closures. The characters, which send an inertia element to the residue of its value at a uniformizer divided by that uniformizer, are defined in the proof of Lemma 15.114.5 (Tag 09EE). The statement for a tower of discrete valuation rings, with no fraction fields and no Galois or finiteness hypotheses, for any groups acting by ring automorphisms and any compatible $\varphi$, is derived here.
