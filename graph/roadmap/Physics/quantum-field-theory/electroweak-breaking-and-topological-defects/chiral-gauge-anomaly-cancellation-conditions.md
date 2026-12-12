# Gauge anomaly cancellation in one Standard Model generation

For left-handed Weyl fermions in a representation of a compact gauge group, the gauge anomaly is the symmetric coefficient $\operatorname{Tr}(T^a\{T^b, T^c\})$. For one generation of the Standard Model with three colours, every cubic and mixed coefficient vanishes, the gravitational sum $\sum Y$ vanishes, and the number of $\mathrm{SU}(2)$ doublets is even.

**Anomaly coefficients.** Let $G$ be a compact Lie group and let a finite set of left-handed Weyl fermion fields (the left-handed chiral components of [Dirac fields](chiral-weyl-decomposition-of-dirac-mass.md), right-handed components being written as left-handed fields in the conjugate representation) transform in a finite-dimensional unitary representation $R$ of $G$. For Hermitian generators $T^a = i\, d\!R(X^a)$, with $(X^a)$ a basis of the Lie algebra $\mathfrak{g}$, the **anomaly coefficient** is

$$
A^{abc} = \operatorname{Tr}_R\!\left( T^a \{T^b, T^c\} \right) = \operatorname{Tr}_R\!\left( T^a T^b T^c + T^a T^c T^b \right),
$$

a tensor totally symmetric in $a, b, c$. The representation is **free of perturbative gauge anomalies** when $A^{abc} = 0$ for all $a, b, c$. For a $\mathrm{U}(1)$ factor with charge (hypercharge) generator $Y$, the **mixed gauge–gravitational anomaly** is $\operatorname{Tr}_R Y$. For a factor $\mathrm{SU}(2)$ of $G$, **Witten's global anomaly**, associated with $\pi_4(\mathrm{SU}(2)) \cong \mathbb{Z}/2$, is absent when the total number of left-handed Weyl $\mathrm{SU}(2)$ doublets (isospin $\tfrac12$, counted once per copy of the other quantum numbers) is even and no other half-integer isospin occurs; this is a sufficient condition, and in general each half-integer isospin representation contributes according to the parity of its Dynkin index.

**One generation.** Let $G = \mathrm{SU}(3)_c \times \mathrm{SU}(2)_L \times \mathrm{U}(1)_Y$ with $N_c = 3$ colours, and let $R$ be the direct sum of the following left-handed Weyl multiplets, written as $(\mathrm{SU}(3), \mathrm{SU}(2))_Y$:

$$
Q : (\mathbf{3}, \mathbf{2})_{1/6}, \quad u^c : (\bar{\mathbf{3}}, \mathbf{1})_{-2/3}, \quad d^c : (\bar{\mathbf{3}}, \mathbf{1})_{1/3}, \quad L : (\mathbf{1}, \mathbf{2})_{-1/2}, \quad e^c : (\mathbf{1}, \mathbf{1})_{1}.
$$

**Theorem.** For this $R$, summing over all $15$ Weyl components:

1. $\mathrm{U}(1)_Y^3$: $\operatorname{Tr} Y^3 = 6 \cdot \left(\tfrac16\right)^3 + 3 \cdot \left(-\tfrac23\right)^3 + 3 \cdot \left(\tfrac13\right)^3 + 2 \cdot \left(-\tfrac12\right)^3 + 1^3 = 0$.
2. Gauge–gravitational: $\operatorname{Tr} Y = 6 \cdot \tfrac16 + 3 \cdot \left(-\tfrac23\right) + 3 \cdot \tfrac13 + 2 \cdot \left(-\tfrac12\right) + 1 = 0$.
3. $\mathrm{SU}(2)_L^2\, \mathrm{U}(1)_Y$: the sum of $Y$ over $\mathrm{SU}(2)$ doublets, each counted once per colour, is $3 \cdot \tfrac16 + \left(-\tfrac12\right) = 0$.
4. $\mathrm{SU}(3)_c^2\, \mathrm{U}(1)_Y$: the sum of $Y$ over colour triplets and antitriplets, each counted once per $\mathrm{SU}(2)$ component, is $2 \cdot \tfrac16 - \tfrac23 + \tfrac13 = 0$.
5. $\mathrm{SU}(3)_c^3$: with $A(\mathbf{3}) = 1$ and $A(\bar{\mathbf{3}}) = -1$ the cubic indices, the sum is $2 \cdot 1 - 1 - 1 = 0$.
6. Witten's condition: the doublets are the $N_c = 3$ colour copies of $Q$ and the lepton doublet $L$, $N_c + 1 = 4$ in total, an even number, and no other half-integer isospin occurs.

All remaining components of $A^{abc}$ vanish identically: $\mathrm{SU}(2)^3$ because $\operatorname{Tr}(\tau^a\{\tau^b, \tau^c\}) = 0$ for every representation of $\mathrm{SU}(2)$, and every component with exactly one $\mathrm{SU}(2)$ or $\mathrm{SU}(3)$ index, or with indices from both nonabelian factors, because the generators of a simple factor are traceless on each irreducible component. Hence $R$ is free of perturbative gauge anomalies, of the mixed gauge–gravitational anomaly and of Witten's $\mathrm{SU}(2)$ anomaly. With the same hypercharges and $N_c$ colours, item 3 becomes $N_c/6 - 1/2$, which vanishes only for $N_c = 3$.

The four hypercharge sums of items 1–4, specialized to fixed $N_c = 3$ and to charges assigned species by species, are the anomaly equations `accCube`, `accGrav`, `accSU2` and `accSU3` of the $n$-family Standard Model in Physlib (see Sources). This page goes beyond them in four ways: it defines the general symmetric tensor $A^{abc}$ for an arbitrary compact group and chiral representation, it includes the hypercharge-independent $\mathrm{SU}(3)^3$ index sum of item 5, it records that the $\mathrm{SU}(2)^2\,\mathrm{U}(1)$ condition fixes $N_c = 3$ for these hypercharges, and it includes Witten's global $\mathrm{SU}(2)$ condition.

## Depends on

- [Chiral decomposition of the Dirac Lagrangian and the origin of fermion masses](chiral-weyl-decomposition-of-dirac-mass.md)

## Proof depends on

None.

## Sources

- S. Weinberg, *The Quantum Theory of Fields, Vol. II: Modern Applications*, Cambridge University Press, 1996. https://doi.org/10.1017/CBO9781139644174, Chapter 22 (anomalies; anomaly-free gauge theories and the Standard Model hypercharge sums).
- C. Bouchiat, J. Iliopoulos and Ph. Meyer, "An anomaly-free version of Weinberg's model", *Physics Letters B* 38 (1972), 519–523.
- D. J. Gross and R. Jackiw, "Effect of anomalies on quasi-renormalizable theories", *Physical Review D* 6 (1972), 477–493.
- E. Witten, "An SU(2) anomaly", *Physics Letters B* 117 (1982), 324–328. https://doi.org/10.1016/0370-2693(82)90728-6
- L. Alvarez-Gaumé and E. Witten, "Gravitational anomalies", *Nuclear Physics B* 234 (1984), 269–330. https://doi.org/10.1016/0550-3213(84)90066-X
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, Chapter 25 (the chiral fermion content of the standard model).
- Physlib, revision `7d983883c51c3b2519026b9fff4a1d9d6bc44ad2`, file `Physlib/Particles/StandardModel/AnomalyCancellation/Basic.lean` (the anomaly cancellation conditions `accGrav`, `accSU2`, `accSU3`, `accCube` for the $n$-family Standard Model without right-handed neutrinos, with rational charges). https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Particles/StandardModel/AnomalyCancellation/Basic.lean
