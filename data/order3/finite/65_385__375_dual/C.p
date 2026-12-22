fof(e261,axiom,![X,Y]: X = m(m(m(X,Y),X),Y)).
fof(e325,axiom,![X,Y]: m(X,Y) = m(X,m(Y,X))).
fof(inj,axiom,![A,X,Y]: (m(X,A)=m(Y,A) => X=Y)).
fof(rj,axiom,![X]: r(j(X))=X).
fof(jr,axiom,![X]: j(r(X))=X).
fof(good,axiom,![U]: m(r(U),U)=j(U)).
fof(g,conjecture,![U]: m(j(j(U)),U)=r(r(U))).
