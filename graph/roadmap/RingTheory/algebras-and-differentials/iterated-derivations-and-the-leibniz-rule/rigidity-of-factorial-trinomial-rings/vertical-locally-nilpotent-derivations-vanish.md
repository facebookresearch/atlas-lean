# Vertical locally nilpotent derivations of trinomial rings vanish

**Lemma (Arzhantsev, Lemma 2, §2, p. 4).** Over an algebraically closed field $K$ of characteristic zero, let $A=K[T_{ij}]/(M_0+M_1+M_2)$, where the $M_i=\prod_{j=1}^{n_i}T_{ij}^{\ell_{ij}}$ have positive exponents in disjoint nonempty blocks and none is linear. Put $n=n_0+n_1+n_2$ and index the standard basis vectors $e_{ij}$ of $\mathbb Z^n$ by the variables $T_{ij}$. Define $L:\mathbb Z^n\to\mathbb Z^2$ by $L(e_{ij})=\ell_{ij}v_i$, with $v_0=(-1,-1)$, $v_1=(1,0)$, and $v_2=(0,1)$. Give $A$ the trinomial lattice grading: the degree of $T_{ij}$ is its coordinate functional restricted to $\ker L$. Let $T$ be the torus with this grading's character lattice, acting by the degree character on each homogeneous piece.

Let $D$ be a locally nilpotent $K$-derivation that shifts homogeneous degrees by a fixed lattice element. Call $D$ vertical if its extension to the fraction field of $A$ kills every rational function fixed by $T$. If $D$ is vertical, then $D=0$.

The proof uses the invariant ratios $M_i/M_k$ for distinct block indices $i,k$: applying $D$ to them gives $D(M_i)M_k=M_iD(M_k)$. The resulting divisibility $M_i\mid D(M_i)$ forces $D(M_i)=0$ by local nilpotence. The product rule for the kernel of a locally nilpotent derivation used in Lemma 2 then gives $D(T_{ij})=0$ for every factor of $M_i$.

## Depends on

- [Lattice grading of a trinomial ring](lattice-grading-of-a-trinomial-ring.md) specifies the grading and hence the torus whose rational invariants define vertical type.
- [Local nilpotence of a derivation](../locally-nilpotent-derivations-and-slices/local-nilpotence.md) gives the nilpotence condition on $D$.

## Sources

- Ivan Arzhantsev, *On rigidity of factorial trinomial hypersurfaces*, *International Journal of Algebra and Computation* **26** (2016), no. 5, 1061–1070, DOI `10.1142/S0218196716500442`; [arXiv:1601.02251v3](https://arxiv.org/abs/1601.02251v3), §2, p. 3 for the grading and p. 4 for the definition of vertical type and Lemma 2.
