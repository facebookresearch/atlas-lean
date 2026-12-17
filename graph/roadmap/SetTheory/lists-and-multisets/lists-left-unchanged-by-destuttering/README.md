# Lists left unchanged by destuttering

For a decidable binary relation $R$, destuttering leaves the empty list empty. On a nonempty list it keeps the first entry, then scans from left to right, keeping an entry $b$ exactly when $R(a,b)$ holds for the last entry $a$ kept. The result equals the original list exactly when $R(x,y)$ holds for every adjacent pair $x,y$ in the original list, in that order.

## Idea

Taking the relation to be inequality gives the familiar test for the absence of consecutive equal entries.

## Statements

- [Lists left unchanged by destuttering (`List.destutter_eq_self_iff`)](lists-left-unchanged-by-destuttering.md).
