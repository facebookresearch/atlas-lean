# Coverability of reset Petri nets is Ackermann-hard

For the finite presentation of reset machines used by the source, deciding whether a reset Petri net has a reachable
marking that covers a given target marking is Ackermann-hard. In the source's complexity convention, this means that
the problem cannot be decided in primitive-recursive time or space.

## Depends on

- [A multi-tape machine deciding a language](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/decides.md)
- [Deterministic time classes on multi-tape machines](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/dtime.md)
- [Reachability for Petri nets with two reset, transfer or doubling arcs is undecidable](../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/decision-problems-for-nets-and-vass/extended-nets-and-affine-vass/reachability-with-two-reset-or-transfer-arcs.md)

## Proof depends on

None.

## Expansion

A ready formal statement must fix a coding of reset-machine coverability instances as Boolean strings and define the
corresponding language and input length. It must then express the lower bound using multi-tape deciders and
$\mathrm{DTIME}$: for every primitive-recursive time bound, no such decider runs within that bound. This requires a
planned prerequisite connecting primitive-recursive functions, such as Mathlib's `Nat.Primrec`, to admissible time
bounds, together with a formal reduction whose coding-size and running-time properties establish the claim. The two
multi-tape-machine pages above provide only the base notions; they do not supply that missing coding or
primitive-recursive-complexity layer.

Schnoebelen's Theorem 6.2 proves the reduction for $R(M(m))$, which the paragraph after the theorem identifies as an
*extended* reset machine rather than a reset machine proper. The conversion of its two extended gadgets to Minsky
machines, needed for actual reset machines, is deferred there to the full version. The paper nevertheless states the
Hardness Theorem and its reset-net conclusion. A formalization must not silently use Theorem 6.2 as the omitted
conversion.

## Sources

- Philippe Schnoebelen, "Revisiting Ackermann-Hardness for Lossy Counter Machines and Reset Petri Nets", in *Mathematical Foundations of Computer Science 2010*, Lecture Notes in Computer Science 6281, pp. 616–628, 2010, doi:[10.1007/978-3-642-15155-2_54](https://doi.org/10.1007/978-3-642-15155-2_54): the introduction and Hardness Theorem (meaning and consequence of Ackermann-hardness), and Section 6, especially Theorem 6.2 and the qualification immediately after it concerning extended reset machines and the conversion deferred to the full version.
