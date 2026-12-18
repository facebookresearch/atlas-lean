# Inada's group-separability theorem

Pairwise majority voting is transitive when, on every triple, preferences are single-peaked, single-caved or group-separable and the electorate is odd, and it is transitive for any electorate when every voter's preference has at most two indifference classes.

**Setting.** Let $N$ be a finite set of voters and $X$ a set with $|X|\ge 3$. The majority relation is $x\,R_M\,y$ iff $|\{i : x\,P_i\,y\}|\ge|\{i : y\,P_i\,x\}|$. For a profile of linear orders and a triple $T$, the restricted profile is *single-peaked* on $T$ if some $a\in T$ is ranked last in $T$ by no voter, *single-caved* if some $a\in T$ is ranked first by no voter, and *group-separable* if some $a\in T$ is ranked second in $T$ by no voter (so $T$ splits into $\{a\}$ and $T\setminus\{a\}$, one block above the other for every voter). A weak order is *dichotomous* if it has at most two indifference classes.

**Theorem (Inada 1964).**

1. If $|N|$ is odd and the profile consists of linear orders that are, on each triple, single-peaked, single-caved or group-separable, then $R_M$ is a linear order.
2. If every voter's weak order is dichotomous, then $R_M$ is transitive for every $|N|$: writing $G_i$ for voter $i$'s top class,

    $$
    x\,R_M\,y\iff |\{i : x\in G_i\}|\ \ge\ |\{i : y\in G_i\}|.
    $$

All three triple conditions in part 1 are instances of value restriction.

## Depends on

None.

## Proof depends on

- [Sen's value-restriction possibility theorem](sen-value-restriction-theorem.md)
- [Value-restricted preference profile](value-restricted-profile.md)

## Sources

- [Inada (1964), A note on the simple majority decision rule, Econometrica 32, 525-531](https://www.econometricsociety.org/publications/econometrica/1964/10/01/note-simple-majority-decision-rule)
