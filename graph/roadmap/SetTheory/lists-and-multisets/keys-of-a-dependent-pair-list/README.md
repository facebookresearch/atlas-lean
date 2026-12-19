# Keys of a dependent pair list

In a dependent pair $(k,v)$, the first component $k$ is the key and the type of the value $v$ may depend on $k$. The keys of a list of such pairs are obtained by taking the first component of each pair, retaining the order and multiplicities of the keys.

## Idea

Two entries with the same key but different payloads still produce two positions in the key list.

## Statements

- [Keys of a dependent pair list (`List.keys`)](keys-of-a-dependent-pair-list.md).
