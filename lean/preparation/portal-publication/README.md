# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Agyingi–Gaba Problem 8.3 on bounded Smyth completeness and nonexpansive iteration

## Original statement

    Formulate and prove the analogue of Theorem 6.5 for a possibly unbounded $q$-hyperconvex $T_0$-quasi-metric space $(X,d)$. Establish the equivalence of the following conditions.
    
    1. Every bounded increasing sequence converges in $d^s$ to its supremum in $X$.
    2. Every bounded left $K$-Cauchy net converges in $d^s$.
    3. Every nonempty bounded directed subset converges as a net indexed by itself in $d^s$ to its supremum in $X$.
    4. Every nonexpansive self-map preserves each existing supremum in $X$ of a nonempty directed subset.
    5. Every nonexpansive self-map preserves each existing supremum in $X$ of an increasing sequence.
    6. Every nonexpansive self-map preserves Yoneda limits of left $K$-Cauchy nets. The condition restricted to bounded nets is equivalent as well.
    
    Under these equivalent conditions, let $T:X\to X$ be nonexpansive and let $a\in X$ satisfy $a\le T(a)$. If $\{T^n(a):n\in\mathbb N\}$ is bounded, prove that $T^n(a)$ converges in $d^s$ to the supremum of the orbit in $X$. This supremum is the least fixed point of $T$ among the points above $a$.

## Source or original work

    Collins Amburo Agyingi and Yaé Ulrich Gaba, Smyth completeness and nonexpansive iteration in q-hyperconvex T0-quasi-metric spaces, arXiv:2611.32417v2 (2026). §8, Problem 8.3, printed p. 18. See §6, Theorem 6.5, printed pp. 14–15.

## Definitions and assumptions

    The distance $d$ is finite and nonnegative, has zero diagonal, satisfies the triangle inequality, and $d(x,y)=d(y,x)=0$ forces $x=y$. Write $x\le y$ for $d(x,y)=0$ and $d^s(x,y)=\max\{d(x,y),d(y,x)\}$. The double-ball property of $q$-hyperconvexity says that for any family of centres $x_i$ and finite radii $r_i,s_i\ge0$ with $d(x_i,x_j)\le r_i+s_j$ for every pair, there exists $z$ with $d(x_i,z)\le r_i$ and $d(z,x_i)\le s_i$ for all $i$.
    
    A subset is bounded when a single finite real bound applies to $d(x,y)$ for every ordered pair of its members. A sequence or net is bounded when its whole range is bounded. Nets are indexed by nonempty directed preorders. A net $(x_i)$ is left $K$-Cauchy when for every $\varepsilon>0$ there is $a$ such that $d(x_i,x_j)<\varepsilon$ whenever $a\le i\le j$. A Yoneda limit $s$ satisfies $d(s,y)=\inf_a\sup_{i\ge a}d(x_i,y)$ for every $y$, using extended real tail suprema. A self-map $T$ is nonexpansive when $d(Tx,Ty)\le d(x,y)$ for all $x,y$.
