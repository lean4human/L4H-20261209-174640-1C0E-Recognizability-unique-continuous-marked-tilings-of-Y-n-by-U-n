# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Recognizability: unique continuous marked tilings of $Y_n$ by $U_n,V_n$, refining each other on $Y$

## Original statement

    Set $U_0=0$, $V_0=1$, $m_n=(n+1)!$, $U_{n+1}=U_n^{2m_n}V_n^{m_n}$, $V_{n+1}=U_n^{m_n}V_n^{2m_n}$, and let $H_n$ be the common length of $U_n$ and $V_n$. Let $Y_n$ be the set of all bi-infinite concatenations of $U_n,V_n$ with every phase modulo $H_n$, and $Y=\bigcap_nY_n$. A marked tiling of $y\in Y_n$ is a phase $\theta\in\{0,\dots,H_n-1\}$ (the position of the origin in its tile) together with a type sequence $t:\mathbb Z\to\{U,V\}$ whose concatenation is $y$. Then for every $n$: (a) every $y\in Y_n$ has exactly one marked tiling; (b) the map $y\mapsto(\theta,t)$ is continuous on $Y_n$; (c) for $y\in Y$ the level-$n$ tiling refines the level-$(n+1)$ tiling, that is $\theta_n=\theta_{n+1}\bmod H_n$, and each $(n+1)$-tile of type $U_{n+1}$ (resp. $V_{n+1}$) splits into $n$-tiles of types $U^{2m_n}V^{m_n}$ (resp. $U^{m_n}V^{2m_n}$). The case $n=0$ is included, with $H_0=1$.

## Source or original work

    Mathesis: kang-jager-2026-universal-permutative-lift-refutation, version 2.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23885964-a-negative-answer-to-kang-jager-s-question-1-10-on-permutative-lifts/blob/5a3d547e494d91c1a79c3d0e2dbcb5d45a693a1f/versions/v2/manuscript/note.tex
    Statement location: quote_1: bytes 4738..4949 sha256 196e87cd8cbcf08277a8737fd0c37c024795ddff636d2e4ad67787cb67335dab; quote_2: bytes 4159..4336 sha256 7d3a21cad9dcb11b53b43cba492689e3a54b1c85c68cc753d06f5effa41932ed; quote_3: bytes 4388..4521 sha256 156e381f98c8c5a1cec06b3173473ace35f380f94138e68c85b90f8ba2756967
    Mathesis target: mathesis-papers/10.5281-zenodo.23885964-a-negative-answer-to-kang-jager-s-question-1-10-on-permutative-lifts/direct-9ba883b418847d42c7ac46a6
    Source SHA-256: ccf2afac0263016b1f85296129c3be0df545e9bd519ce150422ce2329e80bab8
    Target SHA-256: 1c823752f78758eebc4eba03bd03fa5710be7fa0a8f00c33be6699926e397aab
    Public package SHA-256: 4fa82a564aefd4928edcf24d26bffd03043f5b33983bf0ad1a8048572989c1c5

## Definitions and assumptions

    definitions: $U_0=0$, $V_0=1$, $m_n=(n+1)!$, $U_{n+1}=U_n^{2m_n}V_n^{m_n}$, $V_{n+1}=U_n^{m_n}V_n^{2m_n}$, common length $H_n$. $Y_n$ = all bi-infinite concatenations of $U_n,V_n$ with every phase modulo $H_n$; $Y=\bigcap_n Y_n$. A marked tiling of a point of $Y_n$ is a phase $\theta\in[0,H_n)$ (position of the origin in its tile) together with a bi-infinite type sequence in $\{U_n,V_n\}$ whose concatenation is the point.
    
    domains: $n\in\mathbb N$; points $y\in A^{\mathbb Z}$; phases $\theta\in\{0,\dots,H_n-1\}$; type sequences $t:\mathbb Z\to\{U,V\}$.
    
    quantifiers: For every $n$: for every $y\in Y_n$ there is exactly one marked tiling; there is a continuous tiling map on $Y_n$; for every $y\in Y$ the level-$(n+1)$ tiling refines into the level-$n$ tiling.
    
    assumptions: None beyond $y\in Y_n$ (resp. $y\in Y$ for refinement).
    
    boundaries: $n=0$ included ($Y_0=A^{\mathbb Z}$, $H_0=1$, trivial tiling).
    
    nonvacuity: $Y_n$ is nonempty (any type sequence gives a point) and $Y\neq\varnothing$ by compactness and $Y_{n+1}\subseteq Y_n$ (source, Section 2).
    
    prerequisites: Only the word recursion; the transitions $10$ in the type sequence mark parent starts and the run lengths $2m_n$ vs $m_n$ distinguish parent types.
