# The dihedral group is a semidirect product of its rotations and a reflection

Let $n \ge 2$ and let $D_n$ be the dihedral group of order $2n$, with rotations $r_i$ and reflections $s_i$ for $i \in \mathbb{Z}/n\mathbb{Z}$, multiplied by $r_i r_j = r_{i+j}$, $r_i s_j = s_{j-i}$, $s_i r_j = s_{i+j}$ and $s_i s_j = r_{j-i}$; write $r = r_1$ and $s = s_0$. Then $r$ has order $n$, $s$ has order $2$, $s r s^{-1} = r^{-1}$, the cyclic subgroup $\langle r \rangle$ is normal in $D_n$, $\langle r \rangle \langle s \rangle = D_n$ and $\langle r \rangle \cap \langle s \rangle = \{1\}$, and $D_n$ is the semidirect product of its subgroups $\langle r \rangle$ and $\langle s \rangle$: the map $(x, y) \mapsto xy$ is an isomorphism

$$
\langle r \rangle \rtimes_\theta \langle s \rangle \to D_n,
$$

where $\theta\colon \langle s \rangle \to \operatorname{Aut}(\langle r \rangle)$ is given by $\theta(s)(r^i) = r^{-i}$ for all integers $i$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Example 3.9(a), p. 46, with Definition 3.8 and the construction before it, p. 46, and Example 1.17, pp. 13–14, for $D_n$, $r$ and $s$.
- K. Conrad, *Semidirect products*, <https://kconrad.math.uconn.edu/blurbs/grouptheory/semidirect-product.pdf>, Example 3.10, p. 6.
