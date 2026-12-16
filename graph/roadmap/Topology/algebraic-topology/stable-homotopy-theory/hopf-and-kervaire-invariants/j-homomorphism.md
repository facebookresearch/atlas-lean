# The Whitehead J-homomorphism

For integers $k \ge 1$ and $m \ge 1$, the unstable Whitehead $J$-homomorphism $J_{k, m} \colon \pi_k(SO(m)) \to \pi_{k+m}(S^m)$ sends a map $f \colon S^k \to SO(m)$ to the Hopf construction of the induced action $S^k \times S^{m-1} \to S^{m-1}$. Passing to the stable limit $m \to \infty$ defines the stable $J$-homomorphism $J \colon \pi_k(O) \to \pi_k^s$.

Let $k \ge 1$ and $m \ge 1$. Given a based continuous map $f \colon S^k \to SO(m)$, identify $S^{k+m} \cong \partial(D^{k+1} \times D^m) = (S^k \times D^m) \cup_{S^k \times S^{m-1}} (D^{k+1} \times S^{m-1})$ and $S^m \cong D^m / \partial D^m$ (collapsing $S^{m-1} = \partial D^m$ to the basepoint $*$). The **Thom-collapse / Hopf construction** produces a continuous map $J_{k, m}(f) \colon S^{k+m} \to S^m$ sending $(x, v) \in S^k \times D^m$ to the class of $f(x)(v) \in D^m / \partial D^m$ and collapsing all of $D^{k+1} \times S^{m-1}$ to $*$ (matching continuously along $S^k \times S^{m-1}$ because $f(x) \in SO(m)$ preserves $S^{m-1} = \partial D^m$).

This descends to a group homomorphism

$$
J_{k, m} \colon \pi_k(SO(m)) \longrightarrow \pi_{k+m}(S^m)
$$

compatible with the inclusions $SO(m) \hookrightarrow SO(m+1)$ and topological suspension $E \colon \pi_{k+m}(S^m) \to \pi_{k+m+1}(S^{m+1})$. Taking the direct limit as $m \to \infty$ (which stabilizes for $m \ge k + 2$) defines the **stable $J$-homomorphism**

$$
J \colon \pi_k(O) \longrightarrow \pi_k^s \qquad (k \ge 1).
$$

Under the Pontryagin–Thom isomorphism $\Omega_k^{\mathrm{fr}} \xrightarrow{\sim} \pi_k^s$, $J([f])$ is represented by the standard embedded sphere $S^k \subset \mathbb{R}^{k+m}$ whose standard normal framing is twisted by the map $f \colon S^k \to SO(m)$.

## Depends on

- [Comparison of suspension-colimit and spectrum homotopy groups](../spectra-and-the-stable-homotopy-category/spectra-and-framed-bordism/stabilization-colimit-spectrum-homotopy.md)
- [Pontryagin–Thom isomorphism for framed cobordism](../spectra-and-the-stable-homotopy-category/spectra-and-framed-bordism/pontryagin-thom-framed-bordism.md)
- [Suspension homomorphism on homotopy groups](../unstable-to-stable-and-serre-finiteness/suspension-homomorphism.md)

## Proof depends on

- [Comparison of suspension-colimit and spectrum homotopy groups](../spectra-and-the-stable-homotopy-category/spectra-and-framed-bordism/stabilization-colimit-spectrum-homotopy.md)
- [Pontryagin–Thom isomorphism for framed cobordism](../spectra-and-the-stable-homotopy-category/spectra-and-framed-bordism/pontryagin-thom-framed-bordism.md)
- [Freudenthal suspension theorem](../unstable-to-stable-and-serre-finiteness/freudenthal-suspension-theorem.md)

## Sources

- G. W. Whitehead, [“On the homotopy groups of spheres and rotation groups”](https://doi.org/10.2307/1968956), *Annals of Mathematics* **43** (1942), 634–640, Section 3.
- J. F. Adams, [“On the groups $J(X)$ — IV”](https://doi.org/10.1016/0040-9383(66)90004-8), *Topology* **5** (1966), 21–71, Section 1.
