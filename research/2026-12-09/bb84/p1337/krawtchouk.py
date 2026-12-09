"""Exact integer Krawtchouk recurrence; no floating-point arithmetic."""
def krawtchouk_row(m,r):
    row=[1]
    if m:row.append(m-2*r)
    for l in range(1,m):
        num=(m-2*r)*row[-1]-(m-l+1)*row[-2]
        assert num%(l+1)==0
        row.append(num//(l+1))
    return row
