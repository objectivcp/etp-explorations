fof(e261,axiom,![X,Y]: X = m(m(m(X,Y),X),Y)).
fof(e325,axiom,![X,Y]: m(X,Y) = m(X,m(Y,X))).
fof(inj,axiom,![A,X,Y]: (m(X,A)=m(Y,A) => X=Y)).
fof(rj,axiom,![X]: r(j(X))=X).
fof(jr,axiom,![X]: j(r(X))=X).
fof(good,axiom,![U]: m(r(U),U)=j(U)).
fof(gh,axiom,![X]: g(h(X))=X).
fof(hg,axiom,![X]: h(g(X))=X).
fof(cm,axiom,![X]: g(r(X))=r(g(X))).
fof(pk,axiom,![U]: m(g(U),U)=j(j(g(U)))).
fof(g,conjecture,![U]: m(r(r(g(U))),U)=g(U)).
