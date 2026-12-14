# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can a six-edge graph on more than five vertices have a target Ramsey gap?

## Original statement

    Does there exist a graph $G$ with no isolated vertices, exactly six edges and more than five vertices for which $\operatorname{TR}(G)>R(G)$? The question includes both connected and disconnected graphs.

## Source or original work

    Naoki Yoshida. Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders. arXiv preprint, version two, December 3, 2026. Page two, first paragraph after Theorem One dot Two. The definitions are on page one.

## Definitions and assumptions

    All graphs are finite, simple and undirected. Let $K_n$ be the complete graph on $n$ vertices. A red–blue colouring assigns one of two colours to each edge of $K_n$. The ordinary diagonal Ramsey number $R(G)$ is the least positive $n$ such that every such colouring contains a monochromatic copy of $G$.
    
    For an isolate-free target $G$ with $m=|E(G)|\ge 1$, a Ramsey chain consists of monochromatic subgraphs $G_1,\ldots,G_m$ of $K_n$ with pairwise disjoint edge sets and $|E(G_i)|=i$. For $1\le i<m$, the abstract graph $G_i$ embeds as an ordinary subgraph of $G_{i+1}$, so the embedding need not preserve nonedges. The terminal link $G_m$ is isomorphic to $G$. Links may share vertices and their colours may differ. The target Ramsey number $\operatorname{TR}(G)$ is the least positive $n$ such that every red–blue colouring of $K_n$ contains such a chain.
