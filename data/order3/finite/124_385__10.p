% Do the laws E124, E385 imply E10 in every finite magma? The axioms on multiplications hold in every finite magma.
fof(e124,axiom,![X,Y]: X = m(Y,m(m(Y,X),X))).
fof(e385,axiom,![X,Y]: m(X,Y) = m(m(Y,X),Y)).
fof(left,axiom,![A]: ((![X,Y]: (m(A,X)=m(A,Y) => X=Y)) <=> (![Y]: ?[X]: m(A,X)=Y))).
fof(right,axiom,![A]: ((![X,Y]: (m(X,A)=m(Y,A) => X=Y)) <=> (![Y]: ?[X]: m(X,A)=Y))).
fof(left_image,axiom,![A]: ((![Y]: ?[Z]: m(A,m(A,Z))=m(A,Y)) => (![Z,W]: (m(A,m(A,Z))=m(A,m(A,W)) => m(A,Z)=m(A,W))))).
fof(right_image,axiom,![A]: ((![Y]: ?[Z]: m(m(Z,A),A)=m(Y,A)) => (![Z,W]: (m(m(Z,A),A)=m(m(W,A),A) => m(Z,A)=m(W,A))))).
fof(goal,conjecture,![X,Y]: X = m(X,m(Y,X))).
