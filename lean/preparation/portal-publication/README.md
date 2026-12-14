# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A natural cross-ratio factorization of the Ceva coefficient

## Original statement

    “Can the Ceva coefficient be written as a product of cross-ratios in a natural way?”
    
    The Lean target uses the following common-functional construction as one formalization of the question. Use homogeneous lifts $P_i=(p_i,1)$ and $Q_{i,k}=(q_{i,k},1)$. Write $[x,P_i,Q_i]$ for the determinant with columns $x,P_i,Q_{i,1},\ldots,Q_{i,n-1}$. Choose a common linear functional $h$ nonzero on every $P_i$. Its kernel defines the common auxiliary projective hyperplane $H=\mathbb P(\ker h)$. Each vertex has a pencil with coordinates $\pi_i(x)=(h(x),[x,P_i,Q_i])$. Its ordered projective points are the two coordinate axes $O=[1:0]$ and $I=[0:1]$, the image $R_i$ of the predecessor under the pencil followed by the reflection $[a:b]\mapsto[a:-b]$, and the pencil image $S_i$ of the successor. For representatives of the ordered points, use the convention
    $$\operatorname{cr}(O,I;R,S)=\frac{\det(O,R)\det(I,S)}{\det(I,R)\det(O,S)}.$$
    
    Show that each pencil is surjective and that the product of $\operatorname{cr}(O,I;R_i,S_i)$ over the vertices with four distinct projective points equals the Ceva coefficient. Each omitted factor has value $1$ in the determinant formula, and an empty product equals $1$. For a fixed framed cycle, show that the last-coordinate functional is admissible and that the full product is independent of the choice of admissible auxiliary hyperplane. The local factors and the retained indices can change when that hyperplane is replaced. Under the projectivity induced by an invertible linear map $A$ on homogeneous coordinates, transport the vertex and frame lifts by $A$ and the common auxiliary hyperplane to $A(H)$ using $h'=h\circ A^{-1}$. Show that this simultaneous transport preserves each local factor and the set of retained indices.

## Source or original work

    Oleg Karpenkov and Bernd Schulze, Phantoms of frameworks and their stressability, 2026, first arXiv version, Problem Two dot Eleven on page eight.

## Definitions and assumptions

    Let $N\ge 3$ and $n\ge 2$. Take cyclically indexed vertices $p_i\in\mathbb R^n$ and an ordered frame $q_i=(q_{i,1},\ldots,q_{i,n-1})$ in $\mathbb R^n$ at each vertex. Indices are taken modulo $N$. Frame points at different vertices may coincide, and a frame point may itself be a cycle vertex, subject to the bracket conditions below.
    
    For $n+1$ affine points the bracket is the determinant of their homogeneous lifts as columns, and $[a\,b\,q_i]=[a\,b\,q_{i,1}\,\ldots\,q_{i,n-1}]$. Assume $[p_i\,p_{i+1}\,q_i]\ne 0$ and $[p_i\,p_{i+1}\,q_{i+1}]\ne 0$ for every $i$. The coefficient of the oriented cycle is
    $$M(C(p,q))=\prod_{i=1}^N\frac{[p_i\,p_{i+1}\,q_{i+1}]}{[p_i\,p_{i+1}\,q_i]}.$$
