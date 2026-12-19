# Enumerating an ordinal set

For a set $S$ of ordinals and ordinal index $i$, the enumerator is the infimum of those members of $S$ strictly greater than the value at every earlier index $j<i$. If there are no such members, the infimum of the empty set of ordinals is zero.

## Idea

For an unbounded set each step can choose the first member beyond all earlier values. The recursive expression also specifies a value for bounded sets, where that interpretation can run out of members.

## Statements

- [Recursive ordinal enumeration (`Ordinal.enumOrd`)](recursive-ordinal-enumeration.md).
