# Observer split, tensor components and Lorentz invariants of the Faraday bivector

Let $F=\mathbf E+I\mathbf B$ be the [electromagnetic bivector](electromagnetic-bivector-and-lorentz-invariants.md) in the time-positive frame of $C\ell(1,3)$. It has exterior grade two under the Clifford-to-exterior linear equivalence. The electric and magnetic parts in this frame are

$$\mathbf E=\tfrac12(F-\gamma_0 F\gamma_0),\qquad I\mathbf B=\tfrac12(F+\gamma_0 F\gamma_0).$$

Contract $F$ on the right with $\gamma_\nu$, then with $\gamma_\mu$. The resulting scalar is the covariant tensor component $F_{\mu\nu}$. With rows and columns ordered as time followed by the three spatial axes, the components are

$$
(F_{\mu\nu})=\begin{pmatrix}
0&E_1&E_2&E_3\\
-E_1&0&-B_3&B_2\\
-E_2&B_3&0&-B_1\\
-E_3&-B_2&B_1&0
\end{pmatrix}.
$$

The Clifford square is

$$F^2=(\|E\|^2-\|B\|^2)+2(E\cdot B)I.$$

For a Lorentz rotor $R$, put $T(x)=Rx\widetilde R$. Constructing the field from the same coordinates in the transformed frame $T(\gamma_\mu)$ gives $T(F)$, and $T(F)^2=F^2$. This transformed field has electric and magnetic coordinates in the original frame. Every such pair $E',B'$ satisfies

$$\|E'\|^2-\|B'\|^2=\|E\|^2-\|B\|^2,\qquad E'\cdot B'=E\cdot B.$$

## Related topics

- [Versors, rotors, and grade-preserving sandwich automorphisms](../geometric-algebra-and-calculus/versors-rotors-and-sandwich-action.md)

## Sources

- J. Dressel, K. Y. Bliokh and F. Nori, [*Spacetime algebra as a powerful tool for electromagnetism*](https://intra.ee.ucr.edu/~korotkov/QCAMP/publications/pdf/PhysRep.589.1.pdf), *Physics Reports* 589 (2015), 1–71, (3.21)–(3.22), p. 16 (components), (3.42), p. 20 and (5.2), p. 30 (observer split), (3.55)–(3.59), p. 24 (rotations and boosts), and (5.14)–(5.16), p. 33 (square and invariants). The joint frame identity for any rotor and the displayed lowered signs are derived here.
