# Pay once per new wire function

Fix any gate signature with specified finite arities,
an interpretation on a type $U$, and a straight-line program on $n$ inputs. Let $A$ be the set
of functions $(U^n\to U)$ on its input and gate wires and $P$ the set of input projections.
From any program already supplying $P$, all of $A$ can be synthesized while retaining its old
functions, with at most $\max\{|A|-|P|,0\}$ additional gates. Each gate, including a nullary
constant if supplied by the signature, costs one; reading a wire is free.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The bound that charges only newly realized wire functions is proved here.
