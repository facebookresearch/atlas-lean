# The preference order on pre-matchings is a lattice

Let $W$ be a set of workers and $F$ a
set of firms, where each agent $a$ has a strict preference $P(a)$ over the finite sets of its
possible partners, a strict total order, with weak version $R(a)$: $A \mathrel{R(a)} D$ if $A = D$
or $A \mathrel{P(a)} D$. On the pre-matchings, each giving every firm $f$ a finite set of workers
and every worker $w$ a finite set of firms, let $\nu' \le \nu$ if every firm has
$\nu(f) \mathrel{R(f)} \nu'(f)$ and every worker has $\nu'(w) \mathrel{R(w)} \nu(w)$. Let
$\nu \vee \nu'$ give each firm $f$ the better of its two sets, $\nu(f)$ if
$\nu(f) \mathrel{R(f)} \nu'(f)$ and $\nu'(f)$ otherwise, and each worker $w$ the worse,
$\nu'(w)$ if $\nu(w) \mathrel{R(w)} \nu'(w)$ and $\nu(w)$ otherwise; and let $\nu \wedge \nu'$ give
each firm $f$ the worse, $\nu'(f)$ if $\nu(f) \mathrel{R(f)} \nu'(f)$ and $\nu(f)$ otherwise, and
each worker $w$ the better, $\nu(w)$ if $\nu(w) \mathrel{R(w)} \nu'(w)$ and $\nu'(w)$ otherwise.
Then:

1. $\le$ is a partial order: reflexive, transitive and antisymmetric;
2. $\nu \vee \nu'$ is the least upper bound of $\nu$ and $\nu'$: $\nu \le \nu \vee \nu'$,
   $\nu' \le \nu \vee \nu'$, and $\nu \vee \nu' \le \rho$ for every pre-matching $\rho$ with
   $\nu \le \rho$ and $\nu' \le \rho$;
3. $\nu \wedge \nu'$ is the greatest lower bound of $\nu$ and $\nu'$: $\nu \wedge \nu' \le \nu$,
   $\nu \wedge \nu' \le \nu'$, and $\rho \le \nu \wedge \nu'$ for every pre-matching $\rho$ with
   $\rho \le \nu$ and $\rho \le \nu'$.

## Sources

- derived here, for Remark 9.5 of F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273 (not read; unverified), Section 9.2 (p. 251), which states, for finite sets of workers and firms, that the pre-matchings ordered by $\le_F$ form a lattice with these operations, by Remark 9.1 on products of lattices.
