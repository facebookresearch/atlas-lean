# Semisimple representations with the same characteristic polynomials are isomorphic

Let $k$ be a field, $\Phi$ a group and $\varphi, \psi \colon \Phi \to \mathrm{GL}_n(k)$ two semisimple representations. Suppose that
$\det(1 - \varphi(s) T) = \det(1 - \psi(s) T)$ for every $s \in \Phi$. Then $\varphi$ and $\psi$ are isomorphic: there is
$g \in \mathrm{GL}_n(k)$ with $\psi(s) = g \varphi(s) g^{-1}$ for every $s \in \Phi$.

This is the Brauer–Nesbitt theorem, in the form Deligne and Serre use it (p. 523, and Lemme 3.2, p. 513). Wiese proves
the version for an algebra $A$ over $k$ and two $A$-modules of finite dimension over $k$: if every $a \in A$ has the same
characteristic polynomial on both, they have the same composition factors (Theorem 2.4.6). By his Remark 2.4.7 (iii) it is
enough that the characteristic polynomials agree on a spanning set of $A$, such as the elements of $\Phi$, which span
$k[\Phi]$: the proof uses the characteristic polynomials only through the traces, which are linear, and through $p$-th
roots taken one element at a time. For $A = k[\Phi]$ the two modules of $\varphi$ and $\psi$ are semisimple, so they are
determined by their composition factors. Equal traces are not
enough in positive characteristic: in characteristic $p$, the direct sum of $p$ copies of a representation has trace $0$.

## Depends on

This node has no prerequisites.

## Proof depends on

Its proof uses the inputs listed under Expansion.

## Expansion

This node is still to be broken down. A good expansion, following Wiese's proof (Theorem 2.4.6, p. 36), states and
links:

- the reduction from equal characteristic polynomials at the elements of $\Phi$ to equal characteristic polynomials on a
  spanning set of $k[\Phi]$, which is all the proof uses (Wiese's Remark 2.4.7 (iii));
- the reduction to a semisimple algebra $A$ of finite dimension over $k$ and modules with no common composition factor;
- the linear independence, over a splitting field $K$ of $A$, of the characters of the simple $A_K$-modules (Wiese's
  Theorem 2.4.4), which makes all multiplicities divisible by the characteristic $p$, or zero when $p = 0$;
- the descent on dimension that writes each module as a $p$-th power and uses that the characteristic polynomials are
  equal, not only the traces.

Mathlib's characters of finite-dimensional representations (`FDRep.character`, with `FDRep.char_iso`: isomorphic
representations have equal characters) can serve the expansion.

## Sources

- G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, Sommersemester 2008, version of
  13 February 2012, <https://math.uni.lu/~wiese/notes/GalRep.pdf>: Theorem 2.4.6 (Brauer–Nesbitt) and its proof, p. 36 ("Let k be any field and A a k-algebra. Let M, N be two
  A-modules which are finite-dimensional as k-vector spaces. If for all a ∈ A, the characteristic polynomials on M and N
  are equal, then M and N have the same composition factors"), with Theorem 2.4.4 and Remark 2.4.7.
- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): the proof of Lemme 6.13, p. 523, citing Curtis–Reiner, th. 30.16; Lemme 3.2 and its proof, p. 513.
- C. Curtis and I. Reiner, *Representation theory of finite groups and associative algebras*, Interscience, New York
  (1962), th. 30.16, as cited in Deligne–Serre (1974), p. 523, and in Wiese's notes, p. 36; not read.
